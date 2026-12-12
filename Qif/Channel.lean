import Qif.Compiler
import Qif.Sim

/-!
# Exact channel extraction from compiled programs

For an `Artifact Γ a` (a dilated, possibly simplified, compiled C-mode derivation) the compiled
circuit has

* inputs  `Γ♯⁺ ++ α₁ … α_nIn ++ a♯⁻ ++ [r]`,
* outputs `Γ♯⁻ ++ ζ₁ … ζ_nOut ++ a♯⁺ ++ [s]`.

`Channel.column` feeds the system basis state `|i⟩` (an index of `Γ♯⁺ a♯⁻`) with every `α = |1⟩` and the
work register in `|0⟩`, and returns the output column, decomposed as `(ζ, o, w)` (environment,
system output, work).  The channel is clean when `w = 0` everywhere; it is then the
Stinespring channel `ρ ↦ Tr_ζ (V ρ V†)` whose Choi matrix is computed exactly from the columns:

`J[(i, o), (j, o')] = Φ(|i⟩⟨j|)[o, o'] = Σ_ζ ⟨ζ o|V|i⟩ · conj ⟨ζ o'|V|j⟩`.

Everything is exact (`QOmega`) and computed with the sparse simulator, so `decide +kernel` can
check equalities of Choi matrices.
-/

namespace Qif

/-- Dimensions of the compiled layout. -/
structure Layout where
  /-- system input dimension `|Γ♯⁺| · |a♯⁻|` -/
  dIn : Nat
  /-- `|a♯⁻|` -/
  aIn : Nat
  /-- number of environment inputs -/
  nIn : Nat
  /-- packed work input -/
  r : Nat
  /-- system output dimension `|Γ♯⁻| · |a♯⁺|` -/
  dOut : Nat
  /-- `|a♯⁺|` -/
  aOut : Nat
  /-- number of environment sinks -/
  nOut : Nat
  /-- packed work output -/
  s : Nat
  deriving Repr

namespace Artifact

/-- The layout of an artifact. -/
def layout (art : Artifact Γ a) : Layout :=
  let gIn := (ctxPorts true (Γ.map Ty.eraseBit)).prod
  let gOut := (ctxPorts false (Γ.map Ty.eraseBit)).prod
  let aIn := (a.eraseBit.ports false).prod
  let aOut := (a.eraseBit.ports true).prod
  ⟨gIn * aIn, aIn, art.nIn, art.compiled.r, gOut * aOut, aOut, art.nOut, art.compiled.s⟩

end Artifact

namespace Layout

/-- Flat input index of system input `i` with `α = |1…1⟩` and work `|0⟩`. -/
def inIndex (L : Layout) (i : Nat) : Nat :=
  ((i / L.aIn * 2 ^ L.nIn + (2 ^ L.nIn - 1)) * L.aIn + i % L.aIn) * L.r

/-- Decompose a flat output index into `(ζ, o, w)`. -/
def outSplit (L : Layout) (n : Nat) : Nat × Nat × Nat :=
  let q := n / L.s
  let a := q % L.aOut
  let z := q / L.aOut % 2 ^ L.nOut
  let g := q / L.aOut / 2 ^ L.nOut
  (z, g * L.aOut + a, n % L.s)

/-- Recompose `(ζ, o)` with clean work. -/
def outIndex (L : Layout) (z o : Nat) : Nat :=
  ((o / L.aOut * 2 ^ L.nOut + z) * L.aOut + o % L.aOut) * L.s

end Layout

/-- A column `V|i⟩` as `(ζ, o, w, amplitude)` entries. -/
abbrev Column (K : Type) := List ((Nat × Nat × Nat) × K)

section
variable {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]

namespace Channel

/-- Run a circuit on the system basis state `i` (environment `|1…1⟩`, work `|0⟩`). -/
def column {xs ys : Ports} (L : Layout) (c : Circuit xs ys) (i : Nat) : Column K :=
  (Sim.apply c [(L.inIndex i, (1 : K))]).map fun e => (L.outSplit e.1, e.2)

/-- All columns, computed by **one** simulator run: column `i` is tagged by the outer index
block `i · |xs|`, which the simulator never touches (`Sim.run` acts on the middle block only). -/
def columns {xs ys : Ports} (L : Layout) (c : Circuit xs ys) : List (Column K) :=
  let P := xs.prod
  let out := Sim.apply c ((List.range L.dIn).map fun i => (i * P + L.inIndex i, (1 : K)))
  (List.range L.dIn).map fun i =>
    (out.filter fun e => e.1 / P == i).map fun e => (L.outSplit (e.1 % P), e.2)

/-- Lexicographic order on `(ζ, o, w)`. -/
def keyLe (a b : Nat × Nat × Nat) : Bool :=
  a.1 < b.1 || (a.1 == b.1 && (a.2.1 < b.2.1 || (a.2.1 == b.2.1 && a.2.2 ≤ b.2.2)))

/-- Insertion into a sorted column. -/
def insertSorted (e : (Nat × Nat × Nat) × K) : Column K → Column K
  | [] => [e]
  | f :: l => if keyLe e.1 f.1 then e :: f :: l else f :: insertSorted e l

/-- Canonical form of a column: entries sorted by `(ζ, o, w)` (simulation merges duplicates). -/
def canon (col : Column K) : Column K := col.foldr insertSorted []

/-- The work register is returned clean on every column. -/
def clean (cols : List (Column K)) : Bool :=
  cols.all fun col => col.all fun e => e.1.2.2 == 0

/-- Sum of the entries of a sparse matrix at `(o, o')`. -/
def lookup2 (m : List ((Nat × Nat) × K)) (o o' : Nat) : K :=
  m.foldr (fun e acc => if e.1.1 = o ∧ e.1.2 = o' then e.2 + acc else acc) 0

/-- `Φ(|i⟩⟨j|)` as a sparse matrix over system outputs (partial trace over `ζ`). -/
def block (ci cj : Column K) : List ((Nat × Nat) × K) :=
  ci.flatMap fun e => cj.filterMap fun f =>
    if e.1.1 = f.1.1 then some ((e.1.2.1, f.1.2.1), e.2 * star f.2) else none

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

namespace Artifact

/-- The columns of an artifact's channel (simulation order). -/
def columns (art : Artifact Γ a) : List (Column K) :=
  Channel.columns art.layout art.compiled.circ

/-- The Stinespring isometry `V|i⟩ = Σ ⟨ζ o w|V|i⟩ |ζ o w⟩`, column `i`, canonical order. -/
def isometry (art : Artifact Γ a) : List (Column K) :=
  (art.columns (K := K)).map Channel.canon

/-- The work register is returned clean. -/
def clean (art : Artifact Γ a) : Bool := Channel.clean (art.isometry (K := K))

/-- The Choi matrix of an artifact's channel (meaningful when `clean`). -/
def choi (art : Artifact Γ a) : List (List K) :=
  Channel.choi art.layout.dOut (art.isometry (K := K))

end Artifact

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

/-- Columns `|i, w⟩` (system `i`, work `w`) of the circuit equal `Σ_o M o i |o, w⟩` exactly, for
every `(i, w)` in `ins`.  All columns are simulated in **one** run, column `k` tagged by the outer
index `k` (`QifProof.Sim.apply_batch`), and the result is compared once with the expected sparse
vector in increasing index order, so the kernel evaluates the simulation exactly once. -/
def colsMatch (v : Compiled Γ a) (M : Nat → Nat → K) (ins : List (Nat × Nat)) : Bool :=
  let N := (inputs Γ a).prod * v.r
  let P := (outputs Γ a).prod * v.s
  let tagged := (List.range ins.length).zip ins
  let input := tagged.map fun (k, i, w) => (k * N + (i * v.r + w), (1 : K))
  let expected := tagged.flatMap fun (k, i, w) =>
    (List.range (outputs Γ a).prod).filterMap fun o =>
      if M o i = 0 then none else some (k * P + (o * v.s + w), M o i)
  Sim.sortIdx (Sim.apply v.circ input) == expected

/-- `⟨o, 0| C |i, 0⟩ = M o i` for all system indices, and on every input `|i, 0⟩` the work
register comes back in `|0⟩` (Python `run_clean`). -/
def checkClean (v : Compiled Γ a) (M : Nat → Nat → K) : Bool :=
  v.colsMatch M ((List.range (inputs Γ a).prod).map fun i => (i, 0))

/-- `C = M ⊗ I_work` exactly, including on dirty work states (Python `all_work=True`). -/
def checkFull (v : Compiled Γ a) (M : Nat → Nat → K) : Bool :=
  v.r == v.s &&
    v.colsMatch M ((List.range (inputs Γ a).prod).flatMap fun i =>
      (List.range v.r).map fun w => (i, w))

end Compiled

end

end Qif
