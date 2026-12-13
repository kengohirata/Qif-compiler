import QifProof.Circuit.Gate
import QifProof.Linear.Perm
import Qif.Circuit

/-!
# Matrix semantics of the circuit IR

`Circuit.denote : Circuit xs ys → Mat K xs ys` is compositional, for an arbitrary
interpretation `GateInterp K` of the gate names.  Headline theorems:

* `Circuit.denote_unitary`: under a unitary interpretation every IR circuit denotes a unitary
  (no circuit is ever inverted: the IR has no adjoint constructor).
* `Circuit.denote_ctrl`: the derived controlled circuit is `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B`.

See `docs/architecture-plan.md` §6.2.
-/

namespace Qif

open Mat

namespace Mat
variable {K : Type} [Lean.Grind.CommRing K] {xs ys zs : Ports}

/-- Coherent control with the control **first**: `|0⟩⟨0| ⊗ A + |1⟩⟨1| ⊗ B`. -/
def ctrlFirst (A B : Mat K xs ys) : Mat K (2 :: xs) (2 :: ys) :=
  add (kron (proj 0) A) (kron (proj 1) B)

theorem ctrlFirst_mul_ctrlFirst (A B : Mat K ys zs) (C D : Mat K xs ys) :
    ctrlFirst A B ⬝ ctrlFirst C D = ctrlFirst (A ⬝ C) (B ⬝ D) := by
  unfold ctrlFirst
  show ((kron (proj 0) A : Mat K ([2] ++ ys) ([2] ++ zs)) + kron (proj 1) B) ⬝
      ((kron (proj 0) C : Mat K ([2] ++ xs) ([2] ++ ys)) + kron (proj 1) D) =
    (kron (proj 0) (A ⬝ C) : Mat K ([2] ++ xs) ([2] ++ zs)) + kron (proj 1) (B ⬝ D)
  rw [add_mul, mul_add, mul_add]
  simp only [kron_mul_kron, proj_mul_proj]
  simp

/-- Moving the control from first to last position. -/
theorem bswap_ctrlFirst (A B : Mat K xs ys) :
    bswapMat [2] ys ⬝ ctrlFirst A B = mux A B ⬝ bswapMat [2] xs := by
  unfold ctrlFirst mux
  show bswapMat [2] ys ⬝ ((kron (proj 0) A : Mat K ([2] ++ xs) ([2] ++ ys)) + kron (proj 1) B) =
    ((kron A (proj 0) : Mat K (xs ++ [2]) (ys ++ [2])) + kron B (proj 1)) ⬝ bswapMat [2] xs
  rw [mul_add, add_mul, kron_bswap, kron_bswap]

theorem bswap_mux (A B : Mat K xs ys) :
    bswapMat ys [2] ⬝ mux A B = ctrlFirst A B ⬝ bswapMat xs [2] := by
  unfold ctrlFirst mux
  show bswapMat ys [2] ⬝ ((kron A (proj 0) : Mat K (xs ++ [2]) (ys ++ [2])) + kron B (proj 1)) =
    ((kron (proj 0) A : Mat K ([2] ++ xs) ([2] ++ ys)) + kron (proj 1) B) ⬝ bswapMat xs [2]
  rw [mul_add, add_mul, kron_bswap, kron_bswap]

end Mat

section
variable {K : Type} [Scalar K] [GateInterp K]

namespace Circuit

/-- The matrix denoted by a circuit. -/
def denote : {xs ys : Ports} → Circuit xs ys → Mat K xs ys
  | _, _, .id xs => Mat.id xs
  | _, _, .gate g => GateInterp.gmat g
  | _, _, .bswap xs ys => Mat.bswapMat xs ys
  | _, _, .regroup xs ys h => Mat.regroupMat xs ys h
  | _, _, .comp c₁ c₂ => denote c₂ ⬝ denote c₁
  | _, _, .par c₁ c₂ => denote c₁ ⊗ₖ denote c₂
  | _, _, .mux c₀ c₁ => Mat.mux (denote c₀) (denote c₁)

variable {xs ys zs us vs : Ports}

@[simp] theorem denote_id : (Circuit.id xs).denote = (Mat.id xs : Mat K xs xs) := rfl
@[simp] theorem denote_gate (g : Gate) : (gate g).denote = (GateInterp.gmat g : Mat K _ _) :=
  rfl
@[simp] theorem denote_bswap :
    (bswap xs ys).denote = (Mat.bswapMat xs ys : Mat K _ _) := rfl
@[simp] theorem denote_comp (c₁ : Circuit xs ys) (c₂ : Circuit ys zs) :
    (c₁ ⨾ c₂).denote = (c₂.denote ⬝ c₁.denote : Mat K xs zs) := rfl
@[simp] theorem denote_par (c₁ : Circuit xs ys) (c₂ : Circuit us vs) :
    (par c₁ c₂).denote = (c₁.denote ⊗ₖ c₂.denote : Mat K _ _) := rfl
@[simp] theorem denote_mux (c₀ c₁ : Circuit xs ys) :
    (mux c₀ c₁).denote = (Mat.mux c₀.denote c₁.denote : Mat K _ _) := rfl

@[simp] theorem denote_onTail (w : Nat) (c : Circuit xs ys) :
    (onTail w c).denote = (Mat.id [w] ⊗ₖ c.denote : Mat K ([w] ++ xs) ([w] ++ ys)) := rfl

theorem denote_castPorts {xs' ys' : Ports} (h₁ : xs = xs') (h₂ : ys = ys') (c : Circuit xs ys) :
    (castPorts h₁ h₂ c).denote = Mat.castPorts h₁ h₂ (c.denote : Mat K xs ys) := by
  subst h₁; subst h₂; rfl

/-- **T1.** Under an interpretation by unitaries (e.g. the standard Clifford+T one,
`Gate.unitary`), every circuit of the IR denotes a unitary matrix. -/
theorem denote_unitary (hg : ∀ g : Gate, (GateInterp.gmat g : Mat K g.ports g.ports).Unitary) :
    {xs ys : Ports} → (c : Circuit xs ys) → (c.denote : Mat K xs ys).Unitary
  | _, _, .id _ => Mat.Unitary.id
  | _, _, .gate g => hg g
  | _, _, .bswap xs ys => Mat.Unitary.bswapMat xs ys
  | _, _, .regroup xs ys h => Mat.Unitary.regroupMat xs ys h
  | _, _, .comp c₁ c₂ => (denote_unitary hg c₂).mul (denote_unitary hg c₁)
  | _, _, .par c₁ c₂ => (denote_unitary hg c₁).kron (denote_unitary hg c₂)
  | _, _, .mux c₀ c₁ => (denote_unitary hg c₀).mux (denote_unitary hg c₁)

/-- The derived controlled circuit (control first) is `|0⟩⟨0| ⊗ A₀ + |1⟩⟨1| ⊗ A₁`,
where `A_b` is `c` on the active branch and the identity on the other. -/
theorem denote_ctrl (onOne : Bool) (c : Circuit xs xs) :
    (ctrl onOne c).denote =
      (if onOne then Mat.ctrlFirst (Mat.id xs) c.denote else Mat.ctrlFirst c.denote (Mat.id xs) :
        Mat K (2 :: xs) (2 :: xs)) := by
  have key : ∀ A B : Mat K xs xs, (bswapMat xs [2] ⬝ Mat.mux A B) ⬝ bswapMat [2] xs =
      Mat.ctrlFirst A B := by
    intro A B
    rw [Mat.bswap_mux, Mat.mul_assoc, bswapMat_mul_bswapMat, Mat.mul_id]
  cases onOne
  · exact key _ _
  · exact key _ _

end Circuit

end

end Qif
