import QifProof.Compile.Spec

/-!
# Compile specification: gates, injections, casts
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)
open Circuit

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Gates, injections, casts -/

theorem gateV_spec (g : Gate) : (Compiled.gateV g).Spec (sem (K := K) (.gate g)) := by
  refine Compiled.ofCore_spec _ _ (fun ρ β => ?_)
  obtain ⟨p, n⟩ := β
  have hn : (g.ty.ports false).prod = 1 := by rw [(Gate.ports_ty g).2]; rfl
  have e₁ : flat (outState [] (.arr g.ty g.ty) ρ (p, n)) = flat (split p).2 := by
    refine (Basis.flat_split (xs := g.ty.ports false) (ys := g.ty.ports true) p).trans ?_
    rw [Split.flat_lt_one hn, Nat.zero_mul, Nat.zero_add]
  have e₂ : flat (inState [] (.arr g.ty g.ty) ρ (p, n)) = flat (split n).1 := by
    refine (Basis.flat_split (xs := g.ty.ports true) (ys := g.ty.ports false) n).trans ?_
    rw [Split.flat_lt_one hn, Nat.add_zero, hn, Nat.mul_one]
  simp only [denote_comp]
  rw [(Routes.recast _).mul_pre, Circuit.Routes.mul_post' (Routes.recast _)]
  cases g <;> exact mat_congr _ (Basis.regroup_eq_iff.mpr e₁) (Basis.regroup_eq_iff.mpr e₂)

theorem injV_spec (n N : Nat) (hn : 0 < n) (h : n ≤ N) :
    (Compiled.injV n N hn h).Spec (sem (K := K) (.inj n N hn h)) := by
  refine ⟨Nat.lt_of_lt_of_le hn h, fun ρ β w z hz => ?_⟩
  obtain ⟨⟨j, ⟨⟩⟩, ⟨i, ⟨⟩⟩⟩ := β
  change Fin n at w
  change Fin N at z
  have hR := (Routes.bswap (xs := [n]) (ys := [N])).comp
    ((Routes.regroup (xs := [N, n]) (ys := [n, N]) (by simp [Nat.mul_comm])).comp
      (Routes.bswap (xs := [n]) (ys := [N])))
  refine (hR.apply (K := K) ((j, (w, ())) : Basis [N, n]) ((i, (z, ())) : Basis [n, N])).trans ?_
  show _ = if w.val = 0 then (if j.val = i.val then (1 : K) else 0) else 0
  have key : Basis.bswap (xs := [n]) (ys := [N])
      (Basis.regroup (xs := [N, n]) (ys := [n, N]) (by simp [Nat.mul_comm]) (z, (i, ()))) =
      (j, (w, ())) ↔ (w.val = 0 ∧ j.val = i.val) := by
    rw [Basis.bswap_iff, Basis.regroup_eq_iff]
    show flat (xs := [N, n]) (z, (i, ())) = flat (xs := [n, N]) (w, (j, ())) ↔ _
    rw [Basis.flat_pair, Basis.flat_pair, hz, Nat.zero_mul, Nat.zero_add]
    have hi := i.isLt
    have hj := j.isLt
    constructor
    · intro e
      have hw : w.val = 0 := by
        rcases Nat.eq_zero_or_pos w.val with h0 | h0
        · exact h0
        · have := Nat.le_mul_of_pos_left N h0
          omega
      rw [hw, Nat.zero_mul, Nat.zero_add] at e
      exact ⟨hw, e.symm⟩
    · rintro ⟨h1, h2⟩
      rw [h1, h2, Nat.zero_mul, Nat.zero_add]
  refine (ite_congr (c := w.val = 0 ∧ j.val = i.val) (propext key) (fun _ => rfl) (fun _ => rfl)).trans ?_
  by_cases hw : w.val = 0 <;> by_cases hji : j.val = i.val <;> simp [hw, hji]

theorem castV_spec (a b : Ty) (h : a.norm = b.norm) (ha : a.quantum = true)
    (hb : b.quantum = true) : (Compiled.castV a b h).Spec (sem (K := K) (.cast a b h ha hb)) := by
  refine Compiled.ofCore_spec _ _ (fun ρ β => ?_)
  have hx : flat (inState [] (.arr a b) ρ β) =
      flat (split β.2).1 * (b.ports false).prod + flat (split β.2).2 :=
    Basis.flat_split (xs := a.ports true) (ys := b.ports false) β.2
  have hy : flat (outState [] (.arr a b) ρ β) =
      flat (split β.1).1 * (a.ports true).prod + flat (split β.1).2 := by
    refine (Basis.flat_split (xs := a.ports false) (ys := b.ports true) β.1).trans ?_
    rw [Ty.ports_prod_of_norm h true]
  have hR := (Routes.regroup (xs := inputs [] (.arr a b))
      (ys := [(a.ports true).prod, (b.ports false).prod])
      (by simp [inputs, ctxPorts, Ty.ports, List.prod_append])).comp
    ((Routes.bswap (xs := [(a.ports true).prod]) (ys := [(b.ports false).prod])).comp
      (Routes.regroup (ys := outputs [] (.arr a b))
        (by simp [outputs, ctxPorts, Ty.ports, List.prod_append, Ty.ports_prod_of_norm h])))
  refine (hR.apply (K := K) _ _).trans ?_
  simp only [sem, Basis.regroup_eq_iff]
  generalize hu : Basis.regroup _ (inState [] (.arr a b) ρ β) = u
  obtain ⟨u₁, u₂, ⟨⟩⟩ := u
  have hu' := Basis.regroup_eq_iff.mp hu
  rw [Basis.flat_pair, hx] at hu'
  rw [show flat (Basis.bswap (xs := [(a.ports true).prod]) (ys := [(b.ports false).prod])
      (u₁, (u₂, ()))) = u₂.val * (a.ports true).prod + u₁.val from Basis.flat_pair _ _ _, hy]
  have hA := Basis.flat_lt (split β.2).1
  have hB := Basis.flat_lt (split β.2).2
  have hC := Basis.flat_lt (split β.1).1
  have hD := Basis.flat_lt (split β.1).2
  obtain ⟨e₁, e₂⟩ := mul_add_inj hB u₂.isLt hu'
  have hD' := Nat.lt_of_lt_of_eq hD (Ty.ports_prod_of_norm h true).symm
  have key : (u₂.val * (a.ports true).prod + u₁.val =
      flat (split β.1).1 * (a.ports true).prod + flat (split β.1).2) ↔
      (flat (split β.1).2 = flat (split β.2).1 ∧ flat (split β.1).1 = flat (split β.2).2) := by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := mul_add_inj u₁.isLt hD' e
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [← e₁, ← e₂, ← h1, ← h2]
  exact ite_congr (propext key) (fun _ => rfl) (fun _ => rfl)

end

end Qif
