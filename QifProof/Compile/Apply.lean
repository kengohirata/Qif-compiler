import QifProof.Compile.Route

/-!
# The compiled combinators on structured basis states

For every combinator of `Qif/Compile.lean` we compute its matrix entries at basis states of the
form `(Γ⁻ assignment) (A⁺ assignment) (work)` / `(Γ⁺ assignment) (A⁻ assignment) (work)` in terms
of the entries of the children.  Routing is discharged by `Circuit.Routes`; the remaining
products and sums are those of the semantic clauses (`QifProof/Semantics/Pure.lean`).
-/

namespace Qif

open Basis (split append flat)
open scoped Mat
open Sim (flat_append flat_regroup)
open Circuit

/-- Flat-index arithmetic for reassociations and block permutations. -/
macro "flat_arith" : tactic =>
  `(tactic| (dsimp only [inputs, outputs, ctxPorts, Ty.ports, bflat, selectAll, blockAt, dropAt,
      BList.join, BList.select, BList.pickB, Bool.not_true, Bool.not_false, Basis.flat,
      CAsn.inB, CAsn.outB]
             simp only [flat_append, flat_regroup, Basis.flat_unit, Basis.flat, List.prod_append,
               List.prod_cons, List.prod_nil, Nat.mul_one, Nat.add_zero, Nat.one_mul, Nat.zero_add]
             try grind))

/-- Unpacking a work register `[a·b] → [a, b]`. -/
def unpk {a b : Nat} (z : Fin (a * b)) : Fin a × Fin b :=
  let u := Basis.regroup (xs := [a * b]) (ys := [a, b]) (by simp) (z, ())
  (u.1, u.2.1)

theorem unpk_spec {a b : Nat} (z : Fin (a * b)) :
    (unpk z).1.val * b + (unpk z).2.val = z.val := by
  have := flat_regroup (xs := [a * b]) (ys := [a, b]) (by simp) (z, ())
  rw [show z.val = flat (xs := [a * b]) (z, ()) from (Basis.flat_single z ()).symm, ← this]
  exact (Basis.flat_pair (unpk z).1 (unpk z).2 ()).symm

theorem unpk_zero {a b : Nat} {z : Fin (a * b)} (h : z.val = 0) :
    (unpk z).1.val = 0 ∧ (unpk z).2.val = 0 := by
  have := unpk_spec z
  have hb : 0 < b := Nat.lt_of_le_of_lt (Nat.zero_le _) (unpk z).2.isLt
  constructor
  · rcases Nat.eq_zero_or_pos (unpk z).1.val with h1 | h1
    · exact h1
    · have : b ≤ (unpk z).1.val * b := Nat.le_mul_of_pos_left b h1
      omega
  · omega

theorem unpk_eq_zero_iff {a b : Nat} (z : Fin (a * b)) :
    ((unpk z).1.val = 0 ∧ (unpk z).2.val = 0) ↔ z.val = 0 := by
  constructor
  · rintro ⟨h1, h2⟩; have := unpk_spec z; rw [h1, h2] at this; omega
  · exact unpk_zero

/-- Packing back. -/
theorem regroup_unpk {a b : Nat} (z : Fin (a * b)) :
    Basis.regroup (xs := [a, b]) (ys := [a * b]) (by simp) ((unpk z).1, ((unpk z).2, ())) = (z, ()) := by
  rw [Basis.regroup_eq_iff, Basis.flat_pair, Basis.flat_single, unpk_spec]

theorem regroup_unpk' {a b : Nat} (z : Fin (a * b)) :
    Basis.regroup (xs := [a * b]) (ys := [a, b]) (by simp) (z, ()) = ((unpk z).1, ((unpk z).2, ())) :=
  rfl

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Routing at a glance -/

theorem shuffle_mul_pre (bs : List Ports) (is : List Nat) {xs ys zs : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) (N : Mat K ys zs) (z : Basis zs) (x : Basis xs) :
    (N ⬝ (shuffle bs is h₁ h₂).denote) z x = N z (shuffleFn bs is h₁ h₂ x) := by
  obtain ⟨τ, h⟩ := shuffle_routes bs is h₁ h₂
  exact h.mul_pre N z x

theorem shuffle_mul_post (bs : List Ports) (is : List Nat) {xs ys zs : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) (N : Mat K zs xs) {y : Basis ys} {y' : Basis xs}
    (hy : shuffleFn bs is h₁ h₂ y' = y) (z : Basis zs) :
    ((shuffle bs is h₁ h₂).denote ⬝ N) y z = N y' z := by
  obtain ⟨τ, h⟩ := shuffle_routes bs is h₁ h₂
  exact h.mul_post N hy z

theorem shuffle_apply (bs : List Ports) (is : List Nat) {xs ys : Ports} (h₁ : xs = bflat bs)
    (h₂ : bflat (selectAll bs is) = ys) (y : Basis ys) (x : Basis xs) :
    ((shuffle bs is h₁ h₂).denote : Mat K xs ys) y x = if shuffleFn bs is h₁ h₂ x = y then 1 else 0 := by
  obtain ⟨τ, h⟩ := shuffle_routes bs is h₁ h₂
  exact h.apply y x

end

/-! ## Context routing as used by the combinators -/

theorem routeSplitInv_routes (sgn : Bool) {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) :
    ∃ τ, Routes (routeSplitInv sgn s) τ (s.route sgn) := by
  obtain ⟨τ, h⟩ := routeSplit_routes sgn s
  exact ⟨τ, h.adjoint⟩

theorem unpack_routes (a b : Nat) :
    Routes (unpack a b) (Basis.regroup (by simp)) (Basis.regroup (by simp)) :=
  Routes.regroup _

theorem pack_routes (a b : Nat) :
    Routes (pack a b) (Basis.regroup (by simp)) (Basis.regroup (by simp)) :=
  Routes.regroup _

/-- The inverse of the context routing on structured assignments. -/
theorem Routes.route_inv {sgn : Bool} {Γ Γ₁ Γ₂ : Ctx} {s : Split Γ Γ₁ Γ₂} {c : Circuit _ _} {τ}
    (h : Routes c (s.route sgn) τ) (ρ : CAsn Γ) :
    τ (append (CAsn.pB sgn Γ₁ (s.pl ρ)) (CAsn.pB sgn Γ₂ (s.pr ρ))) = CAsn.pB sgn Γ ρ := by
  rw [← routeSplit_pB, h.inv_l]

section
variable {K : Type} [Scalar K] [CliffordT K]

/-! ## Parallel composition (`pair`, `seq`, `letUnit`) -/

theorem parallel_apply {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) {An Ap Bn Bp : Ports}
    {r₁ s₁ r₂ s₂ : Nat}
    (c₁ : Circuit ((ctxPorts true Γ₁ ++ An) ++ [r₁]) ((ctxPorts false Γ₁ ++ Ap) ++ [s₁]))
    (c₂ : Circuit ((ctxPorts true Γ₂ ++ Bn) ++ [r₂]) ((ctxPorts false Γ₂ ++ Bp) ++ [s₂]))
    (ρ : CAsn Γ) (an : Basis An) (bn : Basis Bn) (ap : Basis Ap) (bp : Basis Bp)
    (w : Fin (s₁ * s₂)) (z : Fin (r₁ * r₂)) :
    ((parallel s c₁ c₂).denote : Mat K _ _)
        (append (append (CAsn.outB Γ ρ) (append ap bp)) (w, ()))
        (append (append (CAsn.inB Γ ρ) (append an bn)) (z, ())) =
      (c₁.denote : Mat K _ _) (append (append (CAsn.outB Γ₁ (s.pl ρ)) ap) ((unpk w).1, ()))
          (append (append (CAsn.inB Γ₁ (s.pl ρ)) an) ((unpk z).1, ())) *
        (c₂.denote : Mat K _ _) (append (append (CAsn.outB Γ₂ (s.pr ρ)) bp) ((unpk w).2, ()))
          (append (append (CAsn.inB Γ₂ (s.pr ρ)) bn) ((unpk z).2, ())) := by
  obtain ⟨τ₁, hR₁⟩ := routeSplit_routes true s
  obtain ⟨τ₂, hR₂⟩ := routeSplitInv_routes false s
  have hpre := (hR₁.par (Routes.id (xs := An ++ Bn))).par (unpack_routes r₁ r₂)
  have hpost := (hR₂.par (Routes.id (xs := Ap ++ Bp))).par (pack_routes s₁ s₂)
  unfold parallel
  simp only [denote_comp]
  rw [hpre.mul_pre, shuffle_mul_pre, Mat.mul_assoc]
  rw [hpost.mul_post (y' := append (append (append (CAsn.outB Γ₁ (s.pl ρ)) (CAsn.outB Γ₂ (s.pr ρ)))
    (append ap bp)) ((unpk w).1, ((unpk w).2, ()))) _ (by
      simp only [Basis.split_append]
      rw [show append (CAsn.outB Γ₁ (s.pl ρ)) (CAsn.outB Γ₂ (s.pr ρ)) =
        append (CAsn.pB false Γ₁ (s.pl ρ)) (CAsn.pB false Γ₂ (s.pr ρ)) from rfl,
        ← routeSplit_pB, hR₂.inv_r, regroup_unpk]
      rfl)]
  rw [shuffle_mul_post (y' := append (append (append (CAsn.outB Γ₁ (s.pl ρ)) ap) ((unpk w).1, ()))
    (append (append (CAsn.outB Γ₂ (s.pr ρ)) bp) ((unpk w).2, ()))) _ _ _ _ _
    (shuffleFn_eq (CAsn.outB Γ₁ (s.pl ρ), ap, ((unpk w).1, ()), CAsn.outB Γ₂ (s.pr ρ), bp,
      ((unpk w).2, ()), ()) (by flat_arith) (by flat_arith))]
  simp only [Basis.split_append]
  rw [regroup_unpk']
  rw [show (s.route true (CAsn.inB Γ ρ)) =
      append (CAsn.inB Γ₁ (s.pl ρ)) (CAsn.inB Γ₂ (s.pr ρ)) from routeSplit_pB true s ρ]
  rw [shuffleFn_eq (y := append (append (append (CAsn.inB Γ₁ (s.pl ρ)) an) ((unpk z).1, ()))
    (append (append (CAsn.inB Γ₂ (s.pr ρ)) bn) ((unpk z).2, ())))
    (CAsn.inB Γ₁ (s.pl ρ), CAsn.inB Γ₂ (s.pr ρ), an, bn, ((unpk z).1, ()), ((unpk z).2, ()), ())
    (by have := unpk_spec z; flat_arith) (by flat_arith)]
  rw [denote_par, Mat.kron_apply_append]

end

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- `parallel` with whole assignments of the two cut lists. -/
theorem parallel_apply' {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) {An Ap Bn Bp : Ports}
    {r₁ s₁ r₂ s₂ : Nat}
    (c₁ : Circuit ((ctxPorts true Γ₁ ++ An) ++ [r₁]) ((ctxPorts false Γ₁ ++ Ap) ++ [s₁]))
    (c₂ : Circuit ((ctxPorts true Γ₂ ++ Bn) ++ [r₂]) ((ctxPorts false Γ₂ ++ Bp) ++ [s₂]))
    (ρ : CAsn Γ) (nn : Basis (An ++ Bn)) (pp : Basis (Ap ++ Bp))
    (w : Fin (s₁ * s₂)) (z : Fin (r₁ * r₂)) :
    ((parallel s c₁ c₂).denote : Mat K _ _)
        (append (append (CAsn.outB Γ ρ) pp) (w, ()))
        (append (append (CAsn.inB Γ ρ) nn) (z, ())) =
      (c₁.denote : Mat K _ _) (append (append (CAsn.outB Γ₁ (s.pl ρ)) (split pp).1) ((unpk w).1, ()))
          (append (append (CAsn.inB Γ₁ (s.pl ρ)) (split nn).1) ((unpk z).1, ())) *
        (c₂.denote : Mat K _ _) (append (append (CAsn.outB Γ₂ (s.pr ρ)) (split pp).2) ((unpk w).2, ()))
          (append (append (CAsn.inB Γ₂ (s.pr ρ)) (split nn).2) ((unpk z).2, ())) := by
  have := parallel_apply (K := K) s c₁ c₂ ρ (split nn).1 (split nn).2 (split pp).1 (split pp).2 w z
  rwa [Basis.append_split, Basis.append_split] at this

omit [CliffordT K] in
theorem ite_unpk_mul {a b : Nat} (w : Fin (a * b)) (A B : K) :
    ((if (unpk w).1.val = 0 then A else 0) * (if (unpk w).2.val = 0 then B else 0)) =
      if w.val = 0 then A * B else 0 := by
  by_cases h : w.val = 0
  · obtain ⟨h1, h2⟩ := unpk_zero h
    simp [h, h1, h2]
  · have := mt (unpk_eq_zero_iff w).mp h
    by_cases h1 : (unpk w).1.val = 0 <;> by_cases h2 : (unpk w).2.val = 0 <;> simp_all

end

end Qif
