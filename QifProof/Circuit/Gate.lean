import QifProof.Linear.Mat
import Qif.Circuit.Basic

/-!
# Gate matrices

The matrices of the primitive gates, over any `Scalar K` with an eighth root of unity.
This file is part of the trusted base: it states what the gate names mean.
See `docs/architecture-plan.md` §6.1.
-/

namespace Qif

open Mat CliffordT

section
variable {K : Type} [Lean.Grind.CommRing K]

theorem fin2_cases : ∀ i : Fin 2, i = 0 ∨ i = 1 := by decide

theorem fsum_two (f : Fin 2 → K) : fsum 2 f = f 0 + f 1 := by
  rw [fsum_succ, fsum_succ]; simp

/-- A `2 × 2` matrix `[[a, b], [c, d]]` on one qubit. -/
def Mat.m2 (a b c d : K) : Mat K [2] [2] := fun y x =>
  if y.1 = 0 then (if x.1 = 0 then a else b) else (if x.1 = 0 then c else d)

namespace Mat

omit [Lean.Grind.CommRing K] in
theorem m2_apply (a b c d : K) (y x : Basis [2]) :
    m2 a b c d y x =
      if y.1 = 0 then (if x.1 = 0 then a else b) else (if x.1 = 0 then c else d) := rfl

theorem m2_mul_m2 (a b c d a' b' c' d' : K) :
    m2 a b c d ⬝ m2 a' b' c' d' =
      m2 (a * a' + b * c') (a * b' + b * d') (c * a' + d * c') (c * b' + d * d') := by
  ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp only [mul_apply, bsum_single, fsum_two, m2_apply]
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases x with rfl | rfl <;> simp

theorem id_eq_m2 : (id [2] : Mat K [2] [2]) = m2 1 0 0 1 := by
  ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp only [id_apply, m2_apply]
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases x with rfl | rfl <;> simp

end Mat
end

namespace Mat
variable {K : Type} [Scalar K]

theorem adj_m2 (a b c d : K) : (m2 a b c d)† = m2 (star a) (star c) (star b) (star d) := by
  ext ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  simp only [adj_apply, m2_apply]
  rcases fin2_cases y with rfl | rfl <;> rcases fin2_cases x with rfl | rfl <;> simp

omit [Scalar K] in
theorem m2_congr {a b c d a' b' c' d' : K} (ha : a = a') (hb : b = b') (hc : c = c')
    (hd : d = d') : m2 a b c d = m2 a' b' c' d' := by
  subst ha hb hc hd; rfl

/-- A `2 × 2` matrix is unitary when its columns and rows are orthonormal. -/
theorem Unitary.m2 {a b c d : K}
    (h₁ : star a * a + star c * c = 1) (h₂ : star a * b + star c * d = 0)
    (h₃ : star b * a + star d * c = 0) (h₄ : star b * b + star d * d = 1)
    (h₅ : a * star a + b * star b = 1) (h₆ : a * star c + b * star d = 0)
    (h₇ : c * star a + d * star b = 0) (h₈ : c * star c + d * star d = 1) :
    Unitary (Mat.m2 a b c d) := by
  refine ⟨?_, ?_⟩
  · unfold Isometry
    rw [adj_m2, m2_mul_m2, id_eq_m2]
    exact m2_congr h₁ h₂ h₃ h₄
  · rw [adj_m2, m2_mul_m2, id_eq_m2]
    exact m2_congr h₅ h₆ h₇ h₈

end Mat

/-! ### Basis permutations used by multi-qubit gates -/

/-- `CX`: `|a, b⟩ ↦ |a, b ⊕ a⟩`. -/
def cxPerm : Basis [2, 2] → Basis [2, 2] := fun (a, (b, u)) => (a, (b + a, u))
/-- `SWAP`: `|a, b⟩ ↦ |b, a⟩`. -/
def swapPerm : Basis [2, 2] → Basis [2, 2] := fun (a, (b, u)) => (b, (a, u))
/-- `CCX`: `|a, b, c⟩ ↦ |a, b, c ⊕ ab⟩`. -/
def ccxPerm : Basis [2, 2, 2] → Basis [2, 2, 2] := fun (a, (b, (c, u))) => (a, (b, (c + a * b, u)))
/-- Qudit shift `|i⟩ ↦ |i + k mod d⟩`. -/
def shiftPerm {d : Nat} (k : Fin d) : Basis [d] → Basis [d] := fun (i, u) => (i + k, u)

theorem cxPerm_invol : ∀ b, cxPerm (cxPerm b) = b := by
  rintro ⟨a, b, ⟨⟩⟩; revert a b; decide
theorem swapPerm_invol : ∀ b, swapPerm (swapPerm b) = b := by
  rintro ⟨a, b, ⟨⟩⟩; revert a b; decide
theorem ccxPerm_invol : ∀ b, ccxPerm (ccxPerm b) = b := by
  rintro ⟨a, b, c, ⟨⟩⟩; revert a b c; decide

theorem shiftPerm_neg {d : Nat} (k : Fin d) (b : Basis [d]) :
    shiftPerm (-k) (shiftPerm k b) = b := by
  obtain ⟨i, ⟨⟩⟩ := b
  have : NeZero d := ⟨by have := k.pos; omega⟩
  simp only [shiftPerm, Prod.mk.injEq, and_true]
  grind

theorem shiftPerm_neg' {d : Nat} (k : Fin d) (b : Basis [d]) :
    shiftPerm k (shiftPerm (-k) b) = b := by
  obtain ⟨i, ⟨⟩⟩ := b
  have : NeZero d := ⟨by have := k.pos; omega⟩
  simp only [shiftPerm, Prod.mk.injEq, and_true]
  grind

/-- `CZ` phase. -/
def czPhase {K : Type} [Lean.Grind.CommRing K] : Basis [2, 2] → K :=
  fun (a, (b, _)) => if a = 1 ∧ b = 1 then -1 else 1

/-! ### Gate matrices -/

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- The matrix of a primitive gate. -/
def Gate.mat : (g : Gate) → Mat K g.ports g.ports
  | .x => Mat.m2 0 1 1 0
  | .y => Mat.m2 0 (-iu) iu 0
  | .z => Mat.m2 1 0 0 (-1)
  | .h => Mat.m2 invSqrt2 invSqrt2 invSqrt2 (-invSqrt2)
  | .s => Mat.m2 1 0 0 iu
  | .sdg => Mat.m2 1 0 0 (-iu)
  | .t => Mat.m2 1 0 0 ω
  | .tdg => Mat.m2 1 0 0 (star ω)
  | .cx => Mat.ofFun cxPerm
  | .cz => Mat.diag czPhase
  | .swap => Mat.ofFun swapPerm
  | .ccx => Mat.ofFun ccxPerm
  | .xd _ k => Mat.ofFun (shiftPerm k)

theorem star_ω_mul_ω' : star (ω : K) * ω = 1 := star_ω_mul_ω
theorem ω_mul_star_ω' : (ω : K) * star ω = 1 := ω_mul_star_ω

/-- Scalar side conditions of gate unitarity: simplify, then close with `grind`. -/
local macro "ug" : tactic =>
  `(tactic| ((try simp [star_ω_mul_ω', ω_mul_star_ω']) <;> grind))

/-- **Every primitive gate is unitary.** -/
theorem Gate.unitary (g : Gate) : (g.mat (K := K)).Unitary := by
  have i2 := iu_mul_iu (K := K)
  have r2 := invSqrt2_sq_two (K := K)
  cases g with
  | x =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug)
  | y =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug) (by ug)
  | z =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug)
  | h =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug) (by ug) (by ug)
  | s =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug)
  | sdg =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug)
  | t =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug)
  | tdg =>
    exact Mat.Unitary.m2 (by ug) (by ug) (by ug) (by ug)
      (by ug) (by ug) (by ug) (by ug)
  | cx => exact Mat.Unitary.ofFun cxPerm cxPerm cxPerm_invol cxPerm_invol
  | cz =>
    refine Mat.Unitary.monomial (fun b => b) (fun b => b) (fun _ => rfl) (fun _ => rfl) _ ?_
    rintro ⟨a, b, u⟩
    simp only [czPhase]
    split <;> simp
  | swap => exact Mat.Unitary.ofFun swapPerm swapPerm swapPerm_invol swapPerm_invol
  | ccx => exact Mat.Unitary.ofFun ccxPerm ccxPerm ccxPerm_invol ccxPerm_invol
  | xd d k =>
    exact Mat.Unitary.ofFun (shiftPerm k) (shiftPerm (-k)) (shiftPerm_neg k) (shiftPerm_neg' k)

/-- The symbolic inverse `Gate.adj` denotes the conjugate transpose. -/
theorem Gate.mat_adj (g : Gate) :
    Mat.castPorts (Gate.ports_adj g) (Gate.ports_adj g) (g.adj.mat (K := K)) = (g.mat)† := by
  cases g with
  | x => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | y => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | z => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | h => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | s => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | sdg => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | t => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | tdg => show Mat.m2 _ _ _ _ = (Mat.m2 _ _ _ _)†; rw [Mat.adj_m2]; simp
  | cx =>
    show Mat.ofFun cxPerm = (Mat.ofFun cxPerm)†
    rw [Mat.adj_ofFun cxPerm cxPerm (fun a b => ⟨fun e => by rw [← e, cxPerm_invol],
      fun e => by rw [e, cxPerm_invol]⟩)]
  | cz =>
    show Mat.diag czPhase = (Mat.diag czPhase)†
    rw [Mat.adj_diag]
    apply Mat.diag_congr
    rintro ⟨a, b, u⟩
    simp only [czPhase]
    split <;> simp
  | swap =>
    show Mat.ofFun swapPerm = (Mat.ofFun swapPerm)†
    rw [Mat.adj_ofFun swapPerm swapPerm (fun a b => ⟨fun e => by rw [← e, swapPerm_invol],
      fun e => by rw [e, swapPerm_invol]⟩)]
  | ccx =>
    show Mat.ofFun ccxPerm = (Mat.ofFun ccxPerm)†
    rw [Mat.adj_ofFun ccxPerm ccxPerm (fun a b => ⟨fun e => by rw [← e, ccxPerm_invol],
      fun e => by rw [e, ccxPerm_invol]⟩)]
  | xd d k =>
    show Mat.ofFun (shiftPerm (-k)) = (Mat.ofFun (shiftPerm k))†
    rw [Mat.adj_ofFun (shiftPerm k) (shiftPerm (-k)) (fun a b => ⟨fun e => by rw [← e,
      shiftPerm_neg], fun e => by rw [e, shiftPerm_neg']⟩)]

end

end Qif
