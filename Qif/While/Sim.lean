import Qif.While.Clock
import Qif.Sim
import Qif.Algebra.QOmega

/-!
# Exact simulation of the SWAP clock (`docs/operational-semantics.tex` §5, `docs/manual.md` §5)

The state of the clocked machine is a sparse vector over basis states `(pos, bits)`:

* `pos` is the one-hot position register in compressed form: `0` = running (`p_0 = 1`),
  `j ≥ 1` = waiting at site `j` (`p_j = 1`).  The sweep rules (8) preserve one-hotness, so the
  compressed form is exact: a data gate acts only on `pos = 0` (its control `p_0 = 1`), and
  `SWAP(p_0, p_j)` under `g` exchanges `pos = 0` and `pos = j` when `g` holds.
* `bits` is the data register as a bit mask (`bit q` = data qubit `q`), so registers allocated
  by later rounds start in `|0⟩` for free.

A round sweeps `L_r`, then measures `p_0`: the `pos = 0` part has **returned in round `r`**
(its data and environment are kept for the report), the rest is the unnormalised pending
state, which is extended (`α` qubits of the new blocks set to `1`) and swept by the next
round.  All arithmetic is exact in `ℚ(ζ₈)` (`QOmega`), and every function is structurally
recursive, so `decide +kernel` can run compiled programs (`QifProof/Test/While.lean`).
-/

namespace Qif

namespace While

namespace CSim

/-- A basis key `(pos, bits)`. -/
abbrev Key := Nat × Nat

/-- Sparse state. -/
abbrev SVec := List (Key × QOmega)

/-- Lexicographic order on keys. -/
def keyLt (a b : Key) : Bool := a.1 < b.1 || (a.1 == b.1 && a.2 < b.2)

/-- Merge one entry into a sorted, merged tail (structural, kernel-friendly). -/
def mergeStep (x : Key × QOmega) (mergeTail : SVec → SVec) : SVec → SVec
  | [] => x :: mergeTail []
  | y :: ys =>
    if keyLt x.1 y.1 then x :: mergeTail (y :: ys)
    else if x.1 == y.1 then
      let s := x.2 + y.2
      if s == 0 then mergeTail ys else (x.1, s) :: mergeTail ys
    else y :: mergeStep x mergeTail ys

/-- Merge two sorted merged vectors, adding equal keys and dropping zeros. -/
def mergeAdd : SVec → SVec → SVec
  | [], ys => ys
  | x :: xs, ys => mergeStep x (mergeAdd xs) ys

/-- Pairwise merge of a list of sorted vectors. -/
def mergePairs : List SVec → List SVec
  | x :: y :: rest => mergeAdd x y :: mergePairs rest
  | l => l

/-- Bottom-up merge sort with fuel. -/
def mergeAll : Nat → List SVec → SVec
  | _, [] => []
  | _, [x] => x
  | 0, x :: _ => x
  | n + 1, ps => mergeAll n (mergePairs ps)

/-- Sort, merge duplicates and drop zeros. -/
def normalize (v : SVec) : SVec :=
  let ps := (v.filter fun e => !(e.2 == 0)).map fun e => [e]
  mergeAll (ps.length + 1) ps

/-! ## Bits -/

/-- Bit `q` of a mask. -/
def getBit (b q : Nat) : Bool := (b >>> q) % 2 == 1

/-- Set bit `q` of a mask to `v`. -/
def setBit (b q : Nat) (v : Bool) : Nat :=
  if getBit b q == v then b else if v then b + 2 ^ q else b - 2 ^ q

/-- The big-endian index of the target qubits. -/
def readIdx (b : Nat) (ts : List Nat) : Nat :=
  ts.foldl (fun m t => 2 * m + (if getBit b t then 1 else 0)) 0

/-- Write the big-endian index `m` onto the target qubits. -/
def writeIdx (b : Nat) (ts : List Nat) (m : Nat) : Nat :=
  let k := ts.length
  (ts.zipIdx.foldl (fun (acc : Nat) (e : Nat × Nat) =>
    setBit acc e.1 ((m >>> (k - 1 - e.2)) % 2 == 1)) b)

/-- Do the controls hold? -/
def ctrlsOk (b : Nat) (cs : List (Nat × Bool)) : Bool := cs.all fun c => getBit b c.1 == c.2

/-! ## The sweep -/

/-- Does a flat gate possibly send two basis states to one (then the vector is re-merged)? -/
def spreads (g : QGate) : Bool := Sim.spreads g.toGate

/-- One instruction of the sweep (8) on the compressed state. -/
def step (v : SVec) : CInstr → SVec
  | .gate g =>
    let out := v.flatMap fun e =>
      if e.1.1 == 0 && ctrlsOk e.1.2 g.ctrls then
        let m := readIdx e.1.2 g.targets
        (Sim.gateAct g.gate.toGate m e.2).map fun f => ((0, writeIdx e.1.2 g.targets f.1), f.2)
      else [e]
    if spreads g.gate then normalize out else out
  | .wait j g _ =>
    v.map fun e =>
      if ctrlsOk e.1.2 g then
        if e.1.1 == 0 then ((j, e.1.2), e.2)
        else if e.1.1 == j then ((0, e.1.2), e.2)
        else e
      else e

/-- A whole sweep. -/
def sweepVec (is : List CInstr) (v : SVec) : SVec := is.foldl step v

/-- The binary test on `p_0`: (returned, pending). -/
def test (v : SVec) : SVec × SVec := (v.filter (·.1.1 == 0), v.filter (·.1.1 != 0))

/-- Prepare fresh `α` qubits (`|0⟩ ↦ |1⟩`) on every component. -/
def prepAlphas (qs : List Nat) (v : SVec) : SVec :=
  v.map fun e => ((e.1.1, qs.foldl (fun b q => setBit b q true) e.1.2), e.2)

/-- `Σ |a|²`. -/
def mass (v : SVec) : QOmega := v.foldl (fun s e => s + QOmega.conj e.2 * e.2) 0

/-! ## Runs -/

/-- The result of a run of rounds `0 … R`: the returned part of every round, and the pending
state after round `R`, for every branch (one branch unless the sites are measured). -/
structure Run where
  /-- `returned[r]`: the returned components of round `r`, per branch. -/
  returned : List (List SVec)
  /-- The pending state after the last round, per branch. -/
  pending : List SVec

/-- Split a pending state by wait site (the destructive experiment: measure the whole position
register). -/
def splitSites (v : SVec) : List SVec :=
  let sites := v.foldl (fun acc e => if acc.contains e.1.1 then acc else acc ++ [e.1.1]) []
  sites.map fun j => v.filter (·.1.1 == j)

/-- Rounds `r … R` from the branches `bs` at the entrance of round `r` (lists `Ls[r] …`). -/
def runFrom (Ls : List ClockList) (measureAt : Option Nat) :
    Nat → Nat → List SVec → List (List SVec) × List SVec
  | 0, _, bs => ([], bs)
  | k + 1, r, bs =>
    match Ls[r]? with
    | none => ([], bs)
    | some L =>
      let bs := if r == 0 then bs else bs.map (prepAlphas (L.newAlphas r))
      let outs := bs.map fun b => test (sweepVec L.instrs b)
      let ret := outs.map (·.1)
      let pend := outs.map (·.2)
      let pend := if measureAt == some r then pend.flatMap splitSites else pend
      let rest := runFrom Ls measureAt k (r + 1) pend
      (ret :: rest.1, rest.2)

/-- Run rounds `0 … R` of a compiled program on the initial vector `v₀` (data part; the
position register starts running). -/
def run (w : WProgram) (R : Nat) (v₀ : SVec) (measureAt : Option Nat := none) : Run :=
  let Ls := lists w R
  let r := runFrom Ls measureAt (R + 1) 0 [v₀]
  ⟨r.1, r.2⟩

/-- The initial vector: root `α`s set, program input `ψ` (amplitudes over the big-endian
argument register) on the argument qubits. -/
def initVec (w : WProgram) (ψ : List (Nat × QOmega)) : SVec :=
  let alphas := List.range w.root.nIn
  let base := alphas.foldl (fun b q => setBit b q true) 0
  normalize (ψ.map fun (k, a) => ((0, writeIdx base w.root.argQubits k), a))

/-! ## Reduced states of the result -/

/-- `ρ[o, o'] = Σ_rest a(o, rest) · conj a(o', rest)` on the result qubits `rs` (sparse). -/
def reduced (rs : List Nat) (v : SVec) : List ((Nat × Nat) × QOmega) :=
  let clear (b : Nat) : Nat := rs.foldl (fun b q => setBit b q false) b
  let tagged := v.map fun e => ((e.1.1, clear e.1.2), readIdx e.1.2 rs, e.2)
  tagged.flatMap fun x => tagged.filterMap fun y =>
    if x.1 == y.1 then some ((x.2.1, y.2.1), x.2.2 * QOmega.conj y.2.2) else none

/-- Add sparse matrices. -/
def addMat (m₁ m₂ : List ((Nat × Nat) × QOmega)) : List ((Nat × Nat) × QOmega) :=
  m₂.foldl (fun acc e =>
    match acc.find? (·.1 == e.1) with
    | some _ => acc.map fun f => if f.1 == e.1 then (f.1, f.2 + e.2) else f
    | none => acc ++ [e]) m₁

/-- Entry of a sparse matrix. -/
def matGet (m : List ((Nat × Nat) × QOmega)) (i j : Nat) : QOmega :=
  m.foldl (fun s e => if e.1 == (i, j) then s + e.2 else s) 0

/-- The returned state of round `r` on the result qubits (summed over branches). -/
def roundState (rs : List Nat) (run : Run) (r : Nat) : List ((Nat × Nat) × QOmega) :=
  ((run.returned[r]?).getD []).foldl (fun acc b => addMat acc (reduced rs b)) []

/-- Trace of a sparse matrix of dimension `d`. -/
def matTrace (d : Nat) (m : List ((Nat × Nat) × QOmega)) : QOmega :=
  (List.range d).foldl (fun s i => s + matGet m i i) 0

/-- `(P(0), P(1), P(+), P(−))` of qubit `k` of an `nq`-qubit register (unnormalised). -/
def marginals (nq : Nat) (m : List ((Nat × Nat) × QOmega)) (k : Nat) :
    QOmega × QOmega × QOmega × QOmega :=
  let w := 2 ^ (nq - 1 - k)
  let zs := List.range (2 ^ nq)
  let p0 := zs.foldl (fun s z => if z / w % 2 == 0 then s + matGet m z z else s) 0
  let p1 := zs.foldl (fun s z => if z / w % 2 == 1 then s + matGet m z z else s) 0
  let coh := zs.foldl (fun s z => if z / w % 2 == 0 then s + matGet m z (z + w) else s) 0
  let half := QOmega.ofRat (1 / 2)
  let re2 := coh + QOmega.conj coh
  (p0, p1, half * (p0 + p1 + re2), half * (p0 + p1 - re2))

/-- Halting probability of each round `0 … R`. -/
def haltProbs (run : Run) : List QOmega :=
  run.returned.map fun bs => bs.foldl (fun s b => s + mass b) 0

/-- Pending mass after the last round. -/
def pendingMass (run : Run) : QOmega := run.pending.foldl (fun s b => s + mass b) 0

/-- Cumulative `P(returned by round r ∧ result qubit k = +)`, `r = 0 … R`. -/
def plusSums (w : WProgram) (run : Run) (k : Nat) : List QOmega :=
  let rs := w.root.resQubits
  let per := (List.range run.returned.length).map fun r =>
    (marginals rs.length (roundState rs run r) k).2.2.1
  (List.range per.length).map fun r => (per.take (r + 1)).foldl (· + ·) 0

/-- Cumulative halting probability, `r = 0 … R`. -/
def haltSums (run : Run) : List QOmega :=
  let per := haltProbs run
  (List.range per.length).map fun r => (per.take (r + 1)).foldl (· + ·) 0

end CSim

end While

end Qif
