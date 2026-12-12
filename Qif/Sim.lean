import Qif.Circuit
import Qif.Algebra.Scalar

/-!
# Exact sparse simulation of the circuit IR (`docs/architecture-plan.md` §6.6)

A state is a sparse list of `(flat big-endian index, amplitude)` entries over an exact scalar
field (`QOmega` in tests).  `Sim.run c adj L v` applies `c` (or `c†` when `adj`) to the **middle
block** of every index at stride `L`: an index decomposes as `n = h·(P·L) + m·L + l` with
`m < P` the circuit's input block, `l < L`.  Then

* `par c₁ c₂` runs `c₂` at stride `L`, then `c₁` at stride `L · (out c₂)`;
* `mux c₀ c₁` sends the entries with control bit `⌊n/L⌋ mod 2` to arm 0 / arm 1 at stride `2L`
  (the control is the last wire);
* `bswap`, `regroup` and the permutation gates only relabel indices (`regroup`, and hence
  `recast`, is free, and so is a block swap with a trivial block); only `H`, `Y`, `S`, `T`, …
  multiply amplitudes;
* duplicates are merged and zeros dropped after each `H` (the only gate that can send two basis
  states to a common one) and once more at the end of `apply`.

Cost is `O(#nodes · #entries)`, independent of the full dimension.  All index arithmetic is
`Nat` `*`, `/`, `%`, which the kernel evaluates with GMP, so `decide +kernel` can run compiled
programs.  `QifProof/Sim.lean` proves `Sim.run_spec` / `Sim.apply_eq_denote`: the simulator computes exactly
`Circuit.denote c ⬝ v`.
-/

namespace Qif

namespace Sim

/-- Sparse vectors: `(flat index, amplitude)`; repeated indices are summed. -/
abbrev SVec (K : Type) := List (Nat × K)

section
variable {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]

open CliffordT

/-- Insert an entry, adding it to an existing entry with the same index. -/
def addEntry (e : Nat × K) : SVec K → SVec K
  | [] => [e]
  | f :: v => if f.1 = e.1 then (f.1, f.2 + e.2) :: v else f :: addEntry e v

/-- Merge duplicate indices and drop zero amplitudes. -/
def merge (v : SVec K) : SVec K :=
  (v.foldr addEntry []).filter fun e => !decide (e.2 = 0)

/-- Merge only when asked (merging is `O(n²)`; it never changes `get`). -/
def mergeIf (b : Bool) (v : SVec K) : SVec K := if b then merge v else v

/-- Only `H` can send two distinct basis states to a common one: every other gate is monomial
(a permutation times phases), so it keeps a merged vector merged and nonzero amplitudes nonzero. -/
def spreads : Gate → Bool
  | .h => true
  | _ => false

/-- The image of the basis state `|j⟩` (with amplitude `a`) under a gate, on flat indices of
`g.ports`.  Entries are exactly `⟨i|g|j⟩ · a` (see `QifProof/Sim.lean`). -/
def gateAct : Gate → Nat → K → SVec K
  | .x, j, a => [(if j = 0 then 1 else 0, a)]
  | .y, j, a => if j = 0 then [(1, iu * a)] else [(0, -iu * a)]
  | .z, j, a => if j = 0 then [(0, a)] else [(1, -1 * a)]
  | .h, j, a => if j = 0 then [(0, invSqrt2 * a), (1, invSqrt2 * a)]
      else [(0, invSqrt2 * a), (1, -invSqrt2 * a)]
  | .s, j, a => if j = 0 then [(0, a)] else [(1, iu * a)]
  | .sdg, j, a => if j = 0 then [(0, a)] else [(1, -iu * a)]
  | .t, j, a => if j = 0 then [(0, a)] else [(1, ω * a)]
  | .tdg, j, a => if j = 0 then [(0, a)] else [(1, star ω * a)]
  | .cx, j, a => [(2 * (j / 2) + (j % 2 + j / 2) % 2, a)]
  | .cz, j, a => [(j, if j = 3 then -1 * a else a)]
  | .swap, j, a => [(2 * (j % 2) + j / 2, a)]
  | .ccx, j, a => [(4 * (j / 4) + 2 * (j / 2 % 2) + (j % 2 + j / 4 * (j / 2 % 2)) % 2, a)]
  | .xd d k, j, a => [((j + k.val) % d, a)]

/-- Apply `c` (or `c†` if `adj`) to the middle block at stride `L`. -/
def run : {xs ys : Ports} → Circuit xs ys → Bool → Nat → SVec K → SVec K
  | _, _, .id _, _, _, v => v
  | _, _, .gate g, adj, L, v =>
    let D := g.ports.prod
    let g' := if adj then g.adj else g
    mergeIf (spreads g) (v.flatMap fun e =>
      let m := e.1 / L % D
      (gateAct g' m e.2).map fun f => (e.1 - m * L + f.1 * L, f.2))
  | _, _, .bswap xs ys, adj, L, v =>
    let X := if adj then ys.prod else xs.prod
    let Y := if adj then xs.prod else ys.prod
    if X = 1 ∨ Y = 1 then v else
    v.map fun e =>
      let m := e.1 / L % (X * Y)
      (e.1 - m * L + (m % Y * X + m / Y) * L, e.2)
  | _, _, .regroup .., _, _, v => v
  | _, _, .comp c₁ c₂, adj, L, v =>
    if adj then run c₁ true L (run c₂ true L v) else run c₂ false L (run c₁ false L v)
  | _, _, .par (us := us) (vs := vs) c₁ c₂, adj, L, v =>
    if adj then run c₁ true (L * us.prod) (run c₂ true L v)
    else run c₁ false (L * vs.prod) (run c₂ false L v)
  | _, _, .mux c₀ c₁, adj, L, v =>
    run c₀ adj (2 * L) (v.filter fun e => e.1 / L % 2 == 0) ++
    run c₁ adj (2 * L) (v.filter fun e => e.1 / L % 2 != 0)
  | _, _, .adjoint c, adj, L, v => run c (!adj) L v

/-- `c ⬝ v`. -/
def apply {xs ys : Ports} (c : Circuit xs ys) (v : SVec K) : SVec K := merge (run c false 1 v)

/-- Look up the amplitude of index `i`. -/
def get (v : SVec K) (i : Nat) : K := v.foldr (fun e s => if e.1 = i then e.2 + s else s) 0

/-- `|⟨ψ|ψ⟩|`-style squared norm `Σ |a|²` (assumes merged entries). -/
def normSq (v : SVec K) : K := v.foldr (fun e s => star e.2 * e.2 + s) 0

end

end Sim

end Qif
