import Qif.Compiler
import Qif.Sim

/-!
# Exact channel extraction from compiled programs

For an `CompiledProgram Γ a` (a dilated, possibly simplified, compiled C-mode derivation) the compiled
circuit has

* inputs  `Γ♯⁺ ++ α₁ … α_nIn ++ a♯⁻ ++ z₁ … z_p`,
* outputs `Γ♯⁻ ++ ζ₁ … ζ_nOut ++ a♯⁺`,

where `z₁ … z_p` are the zero-initialised preparation qubits of the register injections (constant
kets); they are consumed by the circuit, and there is no work register.

`Channel.column` feeds the system basis state `|i⟩` (an index of `Γ♯⁺ a♯⁻`) with every `α = |1⟩` and
every `z = |0⟩`, and returns the output column, decomposed as `(ζ, o)` (environment, system
output).  This is the Stinespring isometry `V` of the channel `ρ ↦ Tr_ζ (V ρ V†)`, whose Choi
matrix is computed exactly from the columns:

`J[(i, o), (j, o')] = Φ(|i⟩⟨j|)[o, o'] = Σ_ζ ⟨ζ o|V|i⟩ · conj ⟨ζ o'|V|j⟩`.

Everything is exact (`QOmega`) and computed with the sparse simulator, so `decide +kernel` can
check equalities of Choi matrices.
-/

namespace Qif

/-- Statistics: the number of negative ports of the cut formulas (`app`, `letPair`, `letSeq`),
i.e. the higher-order wires that flow backwards through a cut.  The machine resolves them by
normalisation (no closure ancilla is ever allocated); `simplify` removes the higher-order cuts. -/
def Term.negCuts {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Nat
  | .var .. | .unit | .gate _ | .inj .. | .cast .. | .meas | .bconst _ | .ket _ => 0
  | .exch _ t | .lam t | .awaitQ _ t | .expose _ t | .assocL t | .assocR t | .interch t
  | .embed _ _ t | .glob _ t | .cwhile _ _ t => t.negCuts
  | .pair _ t u | .seq _ t u | .letUnit _ t u => t.negCuts + u.negCuts
  | .mux _ c t e | .cif _ _ c t e => c.negCuts + t.negCuts + e.negCuts
  | .app (a := A) _ f x => f.negCuts + x.negCuts + A.neg
  | .letPair (a := A) (b := B) _ M N => M.negCuts + N.negCuts + A.neg + B.neg
  | .letSeq (a := A) (b := B) _ _ M N₁ N₂ => M.negCuts + N₁.negCuts + N₂.negCuts + A.neg + B.neg

/-- Dimensions of the compiled layout. -/
structure Layout where
  /-- system input dimension `|Γ♯⁺| · |a♯⁻|` -/
  dIn : Nat
  /-- `|a♯⁻|` -/
  aIn : Nat
  /-- number of environment inputs -/
  nIn : Nat
  /-- number of zero-initialised preparation qubits -/
  z : Nat
  /-- system output dimension `|Γ♯⁻| · |a♯⁺|` -/
  dOut : Nat
  /-- `|a♯⁺|` -/
  aOut : Nat
  /-- number of environment sinks -/
  nOut : Nat
  deriving Repr

namespace CompiledProgram

/-- The layout of a compiled program. -/
def layout (art : CompiledProgram Γ a) : Layout :=
  let gIn := (ctxPorts true (Γ.map Ty.eraseBit)).prod
  let gOut := (ctxPorts false (Γ.map Ty.eraseBit)).prod
  let aIn := (a.eraseBit.ports false).prod
  let aOut := (a.eraseBit.ports true).prod
  ⟨gIn * aIn, aIn, art.nIn, art.compiled.z, gOut * aOut, aOut, art.nOut⟩

end CompiledProgram

namespace Layout

/-- Flat input index of system input `i` with `α = |1…1⟩` and the preparation qubits in `|0⟩`
(they are the last wires, so they contribute the factor `2 ^ z`). -/
def inIndex (L : Layout) (i : Nat) : Nat :=
  ((i / L.aIn * 2 ^ L.nIn + (2 ^ L.nIn - 1)) * L.aIn + i % L.aIn) * 2 ^ L.z

/-- Decompose a flat output index into `(ζ, o)`. -/
def outSplit (L : Layout) (n : Nat) : Nat × Nat :=
  let a := n % L.aOut
  let z := n / L.aOut % 2 ^ L.nOut
  let g := n / L.aOut / 2 ^ L.nOut
  (z, g * L.aOut + a)

/-- Recompose `(ζ, o)`. -/
def outIndex (L : Layout) (z o : Nat) : Nat :=
  (o / L.aOut * 2 ^ L.nOut + z) * L.aOut + o % L.aOut

end Layout

/-- A column `V|i⟩` as `(ζ, o, amplitude)` entries. -/
abbrev Column (K : Type) := List ((Nat × Nat) × K)

section
variable {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]

namespace Channel

/-- Run a circuit on the system basis state `i` (environment `|1…1⟩`, preparation qubits
`|0⟩`). -/
def column {xs ys : Ports} (L : Layout) (c : Circuit xs ys) (i : Nat) : Column K :=
  (Sim.apply c [(L.inIndex i, (1 : K))]).map fun e => (L.outSplit e.1, e.2)

/-- All columns, computed by **one** simulator run: column `i` is tagged by the outer index
block `i · |xs|`, which the simulator never touches (`Sim.run` acts on the middle block only). -/
def columns {xs ys : Ports} (L : Layout) (c : Circuit xs ys) : List (Column K) :=
  let P := xs.prod
  let out := Sim.apply c ((List.range L.dIn).map fun i => (i * P + L.inIndex i, (1 : K)))
  (List.range L.dIn).map fun i =>
    (out.filter fun e => e.1 / P == i).map fun e => (L.outSplit (e.1 % P), e.2)

/-- Lexicographic order on `(ζ, o)`. -/
def keyLe (a b : Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && a.2 ≤ b.2)

/-- Insertion into a sorted column. -/
def insertSorted (e : (Nat × Nat) × K) : Column K → Column K
  | [] => [e]
  | f :: l => if keyLe e.1 f.1 then e :: f :: l else f :: insertSorted e l

/-- Canonical form of a column: entries sorted by `(ζ, o)` (simulation merges duplicates). -/
def canon (col : Column K) : Column K := col.foldr insertSorted []

/-- Sum of the entries of a sparse matrix at `(o, o')`. -/
def lookup2 (m : List ((Nat × Nat) × K)) (o o' : Nat) : K :=
  m.foldr (fun e acc => if e.1.1 = o ∧ e.1.2 = o' then e.2 + acc else acc) 0

/-- `Φ(|i⟩⟨j|)` as a sparse matrix over system outputs (partial trace over `ζ`). -/
def block (ci cj : Column K) : List ((Nat × Nat) × K) :=
  ci.flatMap fun e => cj.filterMap fun f =>
    if e.1.1 = f.1.1 then some ((e.1.2, f.1.2), e.2 * star f.2) else none

/-- The Choi matrix `J[(i,o),(j,o')] = Φ(|i⟩⟨j|)[o,o']`, dense, row index `i·dOut + o`. -/
def choi (dOut : Nat) (cols : List (Column K)) : List (List K) :=
  cols.flatMap fun ci => (List.range dOut).map fun o =>
    cols.flatMap fun cj => let b := block ci cj; (List.range dOut).map fun o' => lookup2 b o o'

/-- The Choi matrix of a channel given by Kraus operators `K k o i` (`nK` of them). -/
def choiOfKraus (dIn dOut nK : Nat) (kr : Nat → Nat → Nat → K) : List (List K) :=
  (List.range dIn).flatMap fun i => (List.range dOut).map fun o =>
    (List.range dIn).flatMap fun j => (List.range dOut).map fun o' =>
      (List.range nK).foldr (fun k acc => kr k o i * star (kr k o' j) + acc) 0

/-- `Φ(ρ)` for `ρ = |ψ⟩⟨ψ|` (sparse `ψ` over system inputs), as a sparse matrix. -/
def outState (cols : List (Column K)) (ψ : List (Nat × K)) : List ((Nat × Nat) × K) :=
  ψ.flatMap fun a => ψ.flatMap fun b =>
    match cols[a.1]?, cols[b.1]? with
    | some ci, some cj => (block ci cj).map fun e => (e.1, a.2 * star b.2 * e.2)
    | _, _ => []

/-- `Tr (Π ρ)` for a projector given by its matrix entries `Π o' o`. -/
def expect (ρ : List ((Nat × Nat) × K)) (proj : Nat → Nat → K) : K :=
  ρ.foldr (fun e acc => proj e.1.2 e.1.1 * e.2 + acc) 0

/-- Trace of `Φ(|i⟩⟨i|)` summed over a basis: `Σ_i Tr Φ(|i⟩⟨i|)` (equals `dIn` iff TP on the
diagonal). -/
def traceSum (cols : List (Column K)) : K :=
  cols.foldr (fun c acc => c.foldr (fun e a => star e.2 * e.2 + a) 0 + acc) 0

end Channel

namespace CompiledProgram

/-- The columns of a compiled program's channel (simulation order). -/
def columns (art : CompiledProgram Γ a) : List (Column K) :=
  Channel.columns art.layout art.compiled.circ

/-- The Stinespring isometry `V|i⟩ = Σ ⟨ζ o|V|i⟩ |ζ o⟩`, column `i`, canonical order. -/
def isometry (art : CompiledProgram Γ a) : List (Column K) :=
  (art.columns (K := K)).map Channel.canon

/-- The Choi matrix of a compiled program's channel. -/
def choi (art : CompiledProgram Γ a) : List (List K) :=
  Channel.choi art.layout.dOut (art.isometry (K := K))

end CompiledProgram

/-! ## Exact checks of compiled Q-mode terms against a target matrix -/

namespace Sim

/-- Insert into a list sorted by index. -/
def insertIdx (e : Nat × K) : SVec K → SVec K
  | [] => [e]
  | f :: l => if e.1 ≤ f.1 then e :: f :: l else f :: insertIdx e l

/-- Sort a sparse vector by index (`apply` already merges duplicates and drops zeros). -/
def sortIdx (v : SVec K) : SVec K := v.foldr insertIdx []

end Sim

namespace Compiled

/-- Columns `|i, 0⟩` (system `i`, preparation qubits `|0⟩`) of the circuit equal `Σ_o M o i |o⟩`
exactly, for every `i` in `ins`.  All columns are simulated in **one** run, column `k` tagged by
the outer index `k` (`QifProof.Sim.apply_batch`), and the result is compared once with the
expected sparse vector in increasing index order, so the kernel evaluates the simulation exactly
once. -/
def colsMatch (v : Compiled Γ a) (M : Nat → Nat → K) (ins : List Nat) : Bool :=
  let N := (inputs Γ a).prod * 2 ^ v.z
  let P := (outputs Γ a).prod
  let tagged := (List.range ins.length).zip ins
  let input := tagged.map fun (k, i) => (k * N + i * 2 ^ v.z, (1 : K))
  let expected := tagged.flatMap fun (k, i) =>
    (List.range P).filterMap fun o =>
      if M o i = 0 then none else some (k * P + o, M o i)
  Sim.sortIdx (Sim.apply v.circ input) == expected

/-- `⟨o| C |i, 0⟩ = M o i` for all system indices `i` and outputs `o` (the preparation qubits
start in `|0⟩`). -/
def check (v : Compiled Γ a) (M : Nat → Nat → K) : Bool :=
  v.colsMatch M (List.range (inputs Γ a).prod)

end Compiled

end

end Qif
