import QifProof.Circuit.Semantics
import Qif.Algebra.QOmega

/-!
# `muxGate`: phase-exact correctness (T3)

`muxOf a₀ a₁ : Circuit (2 :: xs) (xs ++ [2])` takes the control first and returns it last.
We prove, for arbitrary arms and with no phase normalisation:

* `muxOf_denote`: the full matrix is `(A₀ ⊗ |0⟩⟨0| + A₁ ⊗ |1⟩⟨1|) ∘ SWAP`;
* `muxOf_apply`: `⟨y, c'| M |c, x⟩ = δ_{c c'} ⟨y|A_c|x⟩`;
* `muxOf_ket`: `|c⟩ ⊗ |ψ⟩ ↦ (A_c |ψ⟩) ⊗ |c⟩`;
* `muxOf_plus`: `|+⟩ ⊗ |ψ⟩ ↦ (1/√2)(A₀|ψ⟩ ⊗ |0⟩ + A₁|ψ⟩ ⊗ |1⟩)` (relative phases kept);

and the same for `muxGate g₀ g₁`, plus concrete `4 × 4` checks over `ℚ(ζ₈)`.
-/

namespace Qif

open Mat CliffordT

namespace Mat
variable {K : Type} [Lean.Grind.CommRing K]

theorem bswapMat_nil : (bswapMat [] [] : Mat K ([] ++ []) ([] ++ [])) = id ([] ++ []) := by
  ext y x
  rfl

/-- The computational basis state `|c⟩` of one qubit. -/
def qket (c : Fin 2) : Vec K [2] := ket (xs := [2]) (c, ())

theorem proj_mul_qket (b c : Fin 2) :
    proj b ⬝ (qket c : Vec K [2]) = if b = c then qket c else zero := by
  ext ⟨y, ⟨⟩⟩ u
  simp only [mul_apply, bsum_single, fsum_two, proj, diag_apply, ind, qket, ket_apply]
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases b with rfl | rfl <;>
    rcases fin2_cases c with rfl | rfl <;> simp

end Mat

section
variable {K : Type} [Scalar K] [CliffordT K] {xs : Ports}

/-- `|+⟩ = (|0⟩ + |1⟩)/√2`. -/
def plus : Vec K [2] := invSqrt2 •ₘ (qket 0 + qket 1)

namespace Circuit

/-- **T3 (full matrix).** `muxOf a₀ a₁ = (a₀ ⊗ |0⟩⟨0| + a₁ ⊗ |1⟩⟨1|) ∘ SWAP`, control last. -/
theorem muxOf_denote (a0 a1 : Circuit xs xs) :
    (muxOf a0 a1).denote =
      (Mat.mux a0.denote a1.denote ⬝ bswapMat [2] xs : Mat K (2 :: xs) (xs ++ [2])) := by
  simp only [muxOf, denote_comp, denote_bswap, denote_ctrl, Bool.false_eq_true, ite_false,
    ite_true]
  rw [Mat.mul_assoc, Mat.ctrlFirst_mul_ctrlFirst, Mat.id_mul, Mat.mul_id, Mat.bswap_ctrlFirst]

/-- **T3 (entries).** `⟨y, c'| muxOf a₀ a₁ |c, x⟩ = δ_{c c'} ⟨y| a_c |x⟩`, exactly. -/
theorem muxOf_apply (a0 a1 : Circuit xs xs) (y x : Basis xs) (c' c : Fin 2) :
    (muxOf a0 a1).denote (Basis.append y ((c', ()) : Basis [2])) ((c, x) : Basis (2 :: xs)) =
      (if c' = c then (if c = 0 then a0.denote y x else a1.denote y x) else 0 : K) := by
  rw [muxOf_denote, mul_bswapMat_apply]
  show Mat.mux _ _ (Basis.append y ((c', ()) : Basis [2]))
    (Basis.bswap (Basis.append (xs := [2]) ((c, ()) : Basis [2]) x)) = _
  rw [Basis.bswap_append, Mat.mux_apply]

/-- **T3 (basis control).** `|c⟩ ⊗ |ψ⟩ ↦ (a_c |ψ⟩) ⊗ |c⟩` for every state `ψ`. -/
theorem muxOf_ket (a0 a1 : Circuit xs xs) (c : Fin 2) (ψ : Vec K xs) :
    (muxOf a0 a1).denote ⬝ (qket c ⊗ₖ ψ) =
      (if c = 0 then a0.denote ⬝ ψ else a1.denote ⬝ ψ) ⊗ₖ qket c := by
  rw [muxOf_denote, Mat.mul_assoc, kron_bswap, bswapMat_nil, Mat.mul_id]
  unfold Mat.mux
  show ((kron (denote a0) (proj 0) : Mat K (xs ++ [2]) (xs ++ [2])) + kron (denote a1) (proj 1)) ⬝
      (ψ ⊗ₖ qket c) = _
  rw [Mat.add_mul, kron_mul_kron, kron_mul_kron, proj_mul_qket, proj_mul_qket]
  rcases fin2_cases c with rfl | rfl <;> simp

/-- **T3 (superposition, relative phase).**
`|+⟩ ⊗ |ψ⟩ ↦ (1/√2)(a₀|ψ⟩ ⊗ |0⟩ + a₁|ψ⟩ ⊗ |1⟩)`. -/
theorem muxOf_plus (a0 a1 : Circuit xs xs) (ψ : Vec K xs) :
    (muxOf a0 a1).denote ⬝ (plus ⊗ₖ ψ) =
      invSqrt2 •ₘ ((a0.denote ⬝ ψ) ⊗ₖ qket 0 +
        (a1.denote ⬝ ψ) ⊗ₖ qket 1) := by
  unfold plus
  rw [kron_smul_left, kron_add_left, Mat.mul_smul, Mat.mul_add, muxOf_ket, muxOf_ket]
  simp

/-! ### The gate instance `muxGate` -/

/-- **T3 for gates (full matrix).** -/
theorem muxGate_denote (g0 g1 : Gate) (h : g1.ports = g0.ports) :
    (muxGate g0 g1 h).denote = (Mat.mux g0.mat (Mat.castPorts h h g1.mat) ⬝
      bswapMat [2] g0.ports : Mat K (2 :: g0.ports) (g0.ports ++ [2])) := by
  have := muxOf_denote (K := K) (gate g0) (castPorts h h (gate g1))
  rw [denote_castPorts] at this
  exact this

/-- **T3 for gates (entries)**: `⟨y, c'| muxGate g₀ g₁ |c, x⟩ = δ_{c c'} ⟨y| g_c |x⟩`. -/
theorem muxGate_apply (g0 g1 : Gate) (h : g1.ports = g0.ports) (y x : Basis g0.ports)
    (c' c : Fin 2) :
    (muxGate g0 g1 h).denote (Basis.append y ((c', ()) : Basis [2])) ((c, x) : Basis (2 :: _)) =
      (if c' = c then (if c = 0 then g0.mat y x else Mat.castPorts h h g1.mat y x) else 0 : K) := by
  have := muxOf_apply (K := K) (gate g0) (castPorts h h (gate g1)) y x c' c
  rw [denote_castPorts] at this
  exact this

/-- **T3 for gates (basis control)**: `|c⟩|ψ⟩ ↦ (g_c|ψ⟩)|c⟩`. -/
theorem muxGate_ket (g0 g1 : Gate) (h : g1.ports = g0.ports) (c : Fin 2) (ψ : Vec K g0.ports) :
    (muxGate g0 g1 h).denote ⬝ (qket c ⊗ₖ ψ) =
      (if c = 0 then g0.mat ⬝ ψ else Mat.castPorts h h g1.mat ⬝ ψ) ⊗ₖ
        qket c := by
  have := muxOf_ket (K := K) (gate g0) (castPorts h h (gate g1)) c ψ
  rw [denote_castPorts] at this
  exact this

/-- **T3 for gates (superposition)**: relative phases between the arms are kept exactly. -/
theorem muxGate_plus (g0 g1 : Gate) (h : g1.ports = g0.ports) (ψ : Vec K g0.ports) :
    (muxGate g0 g1 h).denote ⬝ (plus ⊗ₖ ψ) =
      invSqrt2 •ₘ ((g0.mat ⬝ ψ) ⊗ₖ qket 0 +
        (Mat.castPorts h h g1.mat ⬝ ψ) ⊗ₖ qket 1) := by
  have := muxOf_plus (K := K) (gate g0) (castPorts h h (gate g1)) ψ
  rw [denote_castPorts] at this
  exact this

/-- A single-qubit gate's matrix on `[2]`. -/
def _root_.Qif.Gate.mat1 (g : Gate) (h : g.ports = [2]) : Mat K [2] [2] := Mat.castPorts h h g.mat

omit [CliffordT K] in
private theorem cast_mux_aux {p : Ports} (hp : p = [2]) (A₀ A₁ : Mat K p p) :
    Mat.castPorts (congrArg (2 :: ·) hp) (congrArg (· ++ [2]) hp)
        (Mat.mux A₀ A₁ ⬝ bswapMat [2] p : Mat K (2 :: p) (p ++ [2])) =
      Mat.mux (Mat.castPorts hp hp A₀) (Mat.castPorts hp hp A₁) ⬝ bswapMat [2] [2] := by
  subst hp; rfl

omit [Scalar K] [CliffordT K] in
private theorem castPorts_trans {a b c : Ports} (h₁ : a = b) (h₂ : b = c) (A : Mat K a a) :
    Mat.castPorts h₂ h₂ (Mat.castPorts h₁ h₁ A) = Mat.castPorts (h₁.trans h₂) (h₁.trans h₂) A := by
  subst h₁; subst h₂; rfl

/-- **T3, single-qubit arms, as a castless `4 × 4` matrix**: for one-qubit gates `g₀ g₁`,
`muxGate g₀ g₁ = (g₀ ⊗ |0⟩⟨0| + g₁ ⊗ |1⟩⟨1|) ∘ SWAP` on `[2,2]`, control first in, last out. -/
theorem muxGate_denote_qubit (g0 g1 : Gate) (h0 : g0.ports = [2]) (h1 : g1.ports = [2]) :
    Mat.castPorts (congrArg (2 :: ·) h0) (congrArg (· ++ [2]) h0)
        ((muxGate g0 g1 (h1.trans h0.symm)).denote : Mat K _ _) =
      Mat.mux (g0.mat1 h0) (g1.mat1 h1) ⬝ bswapMat [2] [2] := by
  rw [muxGate_denote, cast_mux_aux, castPorts_trans]
  rfl

end Circuit

end

/-! ### Concrete phase-exact checks over `ℚ(ζ₈)` (kernel evaluation) -/

namespace Examples

open Circuit

/-- `1/√2` in `ℚ(ζ₈)`. -/
abbrev r : QOmega := invSqrt2
/-- `i` in `ℚ(ζ₈)`. -/
abbrev ii : QOmega := iu

/-- `muxGate X H`: rows/columns are big-endian flat indices; input `(c, x)`, output `(y, c')`. -/
example : ((muxGate .x .h).denote : Mat QOmega [2, 2] [2, 2]) =
    Mat.ofRows [2, 2] [2, 2] [[0, 1, 0, 0], [0, 0, r, r], [1, 0, 0, 0], [0, 0, r, -r]] := by
  decide +kernel

/-- `muxGate S S†` keeps the relative phase `±i` between the branches. -/
example : ((muxGate .s .sdg).denote : Mat QOmega [2, 2] [2, 2]) =
    Mat.ofRows [2, 2] [2, 2] [[1, 0, 0, 0], [0, 0, 1, 0], [0, ii, 0, 0], [0, 0, 0, -ii]] := by
  decide +kernel

/-- `|+⟩|1⟩ ↦ (S|1⟩|0⟩ + S†|1⟩|1⟩)/√2 = (i|1,0⟩ − i|1,1⟩)/√2`. -/
example : ((muxGate .s .sdg).denote ⬝ (plus ⊗ₖ qket 1) : Mat QOmega ([] ++ []) [2, 2]) =
    Mat.ofRows [] [2, 2] [[0], [0], [r * ii], [-(r * ii)]] := by
  decide +kernel

/-- Negative control: swapping the arms changes the matrix (relative phase is observable). -/
example : ((muxGate .s .sdg).denote : Mat QOmega [2, 2] [2, 2]) ≠ (muxGate .sdg .s).denote := by
  decide +kernel

/-- Negative control: `muxGate Z X ≠ muxGate X Z`. -/
example : ((muxGate .z .x).denote : Mat QOmega [2, 2] [2, 2]) ≠ (muxGate .x .z).denote := by
  decide +kernel

/-- `muxGate T T†` is unitary (also an instance of `Circuit.denote_unitary`). -/
example : (((muxGate .t .tdg).denote : Mat QOmega [2, 2] [2, 2])† ⬝ (muxGate .t .tdg).denote :
    Mat QOmega [2, 2] [2, 2]) = Mat.id [2, 2] := by
  decide +kernel

/-- The `H ⊗ H ⊗ H` involution (plan P2 acceptance check). -/
example : (((Gate.h.mat ⊗ₖ Gate.h.mat) ⊗ₖ Gate.h.mat) ⬝ ((Gate.h.mat ⊗ₖ Gate.h.mat) ⊗ₖ Gate.h.mat) :
    Mat QOmega [2, 2, 2] [2, 2, 2]) = Mat.id [2, 2, 2] := by
  decide +kernel

end Examples

end Qif
