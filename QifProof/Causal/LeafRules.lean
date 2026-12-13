import QifProof.Causal.Cast

/-!
# Causality of the leaf rules (T9)

The compile combinators of the leaf rules (`var`, `unit`, `gate`, `inj`, `cast`) yield causal
circuits.

* `var`, `unit`, `cast` are routings without work (`Compiled.ofCore`): their kernel is the
  doubled entry of the core circuit (`LeafRulesAux.ch_ofCore`).  `var` returns the variable's
  state, `unit` the scalar `1`, and `cast` the regrouping of the argument state (`St_cast`).
* `gate`, `inj` are closed first-order arrows: the arrow's states are exactly the trace-preserving
  kernels, and any unitary with a work register traced out is trace preserving
  (`LeafRulesAux.causC_closedFO`).
-/

namespace Qif
namespace Caus

open Basis (split append)
open Circuit

namespace LeafRulesAux

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- A sum over the basis of an empty wire list is its unique term. -/
theorem bsum_of_nil {xs : Ports} (h : xs = []) (u : Basis xs) (f : Basis xs → K) :
    bsum xs f = f u := by
  subst h; cases u; simp

theorem basis_eq_of_nil {xs : Ports} (h : xs = []) (u v : Basis xs) : u = v := by
  subst h; rfl

/-- A double sum against two Kronecker deltas. -/
theorem sum2_delta {A : FT} (G F : A.T → A.T → K) (a₀ a₁ : A.T)
    (hG : ∀ i i', G i i' = if i = a₀ then (if i' = a₁ then F i i' else 0) else 0) :
    A.sum (fun i => A.sum (fun i' => G i i')) = F a₀ a₁ := by
  simp only [hG, FT.sum_ite_const, FT.sum_ite_eq]

/-- Sums over the assignments of a one-variable context. -/
theorem CF_sum_one (a : Ty) (f : (CF [a]).T → K) :
    (CF [a]).sum f = (AF a).sum (fun y => f (y, ())) := by
  rw [CF_sum, AF_sum]; rfl

end

/-- First-order types have no negative ports. -/
theorem fo_ports_false : (a : Ty) → a.fo = true → a.ports false = []
  | .one, _ => rfl
  | .bit, _ => rfl
  | .qudit _ _, _ => rfl
  | .tensor a b, h => by
    simp only [Ty.fo, Bool.and_eq_true] at h
    simp only [Ty.ports, fo_ports_false a h.1, fo_ports_false b h.2, List.append_nil]
  | .seq a b, h => by
    simp only [Ty.fo, Bool.and_eq_true] at h
    simp only [Ty.ports, fo_ports_false a h.1, fo_ports_false b h.2, List.append_nil]
  | .arr _ _, h => by simp [Ty.fo] at h

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- The output of a closed circuit is its kernel. -/
theorem outC_nil {a : Ty} {r s : Nat} (c : Circuit (inputs [] a ++ [r]) (outputs [] a ++ [s]))
    (σ : CStates K []) (σR : DT K (FT.fin r)) (β β' : Asn a) :
    outC c σ σR β β' = ch c σR ((), β) ((), β') := by
  rw [outC_apply]
  show (ch c σR ((), β) ((), β') * 1 + 0) + 0 = _
  rw [K_add_zero, K_add_zero, K_mul_one]

/-- The kernel of a value without work: the doubled entry of its core circuit. -/
theorem ch_ofCore {Γ : Ctx} {a : Ty} (v : Compiled Γ a) (c : Circuit (inputs Γ a) (outputs Γ a))
    (hv : v = Compiled.ofCore c) (T : CAsn Γ → Asn a → K)
    (hT : ∀ ρ β, (c.denote : Mat K _ _) (outState Γ a ρ β) (inState Γ a ρ β) = T ρ β)
    (σR : DT K (FT.fin v.r)) (hR : pr σR dlt = 1) (q q' : (CF Γ).T × (AF a).T) :
    ch v.circ σR q q' = T q.1 q.2 * star (T q'.1 q'.2) := by
  subst hv
  have e : ∀ (p : (CF Γ).T × (AF a).T) (w : Fin 1) (z : Fin 1),
      ((Compiled.ofCore c).circ.denote : Mat K _ _) (append (outState Γ a p.1 p.2) (w, ()))
        (append (inState Γ a p.1 p.2) (z, ())) = T p.1 p.2 :=
    fun p w z => (ofCore_apply c _ _ w z).trans (hT _ _)
  have h1 : σR (0 : Fin 1) (0 : Fin 1) = 1 := by
    rw [← hR, pr_dlt]; exact (K_add_zero _).symm
  show fsum 1 (fun z => fsum 1 (fun z' => σR z z' * fsum 1 (fun w =>
    ((Compiled.ofCore c).circ.denote : Mat K _ _) (append (outState Γ a q.1 q.2) (w, ()))
        (append (inState Γ a q.1 q.2) (z, ())) *
      star (((Compiled.ofCore c).circ.denote : Mat K _ _) (append (outState Γ a q'.1 q'.2) (w, ()))
        (append (inState Γ a q'.1 q'.2) (z', ())))))) = _
  simp only [e]
  simp [fsum, finAll, h1]

omit [CliffordT K] in
/-- **Unitaries are trace preserving** with a traced work register. -/
theorem iso_trace {xs ys : Ports} {r s : Nat} (U : Mat K (xs ++ [r]) (ys ++ [s]))
    (hU : Mat.Isometry U) (σR : Fin r → Fin r → K) (hR : fsum r (fun z => σR z z) = 1)
    (x x' : Basis xs) :
    bsum ys (fun y => fsum r (fun z => fsum r (fun z' => σR z z' * fsum s (fun w =>
      U (append y (w, ())) (append x (z, ())) * star (U (append y (w, ())) (append x' (z', ()))))))) =
      if x = x' then 1 else 0 := by
  have hiso : ∀ X X' : Basis (xs ++ [r]), bsum ys (fun y => fsum s (fun w =>
      U (append y (w, ())) X * star (U (append y (w, ())) X'))) = if X' = X then 1 else 0 := by
    intro X X'
    have e := congrFun (congrFun hU X') X
    rw [Mat.mul_apply, Mat.id_apply, bsum_append] at e
    rw [← e]
    refine bsum_congr fun y => ?_
    rw [bsum_single]
    refine fsum_congr fun w => ?_
    rw [Mat.adj_apply]
    exact Lean.Grind.CommRing.mul_comm _ _
  have step : ∀ z z' : Fin r, bsum ys (fun y => σR z z' * fsum s (fun w =>
      U (append y (w, ())) (append x (z, ())) * star (U (append y (w, ())) (append x' (z', ()))))) =
      if x = x' then (if z' = z then σR z z' else 0) else 0 := by
    intro z z'
    rw [← bsum_mul_left, hiso]
    simp only [Basis.append_inj]
    by_cases hx : x = x'
    · subst hx
      by_cases hz : z' = z
      · subst hz; simp
      · simp [hz]
    · have hx' : ¬ x' = x := fun e => hx e.symm
      simp [hx, hx']
  simp only [bsum_fsum_comm, step, fsum_ite_const, fsum_ite_eq, hR]

/-- **Closed first-order arrows**: every circuit of shape `⊢ A ⊸ B` with `A`, `B` first-order is
causal (its unitary is trace preserving after tracing the work register). -/
theorem causC_closedFO {A B : Ty} (hA : A.fo = true) (hB : B.fo = true) {r s : Nat}
    (c : Circuit (inputs [] (.arr A B) ++ [r]) (outputs [] (.arr A B) ++ [s])) : CausC K c := by
  intro σ σR hR
  have eA := fo_ports_false A hA
  have eB := fo_ports_false B hB
  obtain ⟨n₀⟩ : Nonempty (Basis (B.ports false)) := by rw [eB]; exact ⟨()⟩
  refine (St_arr A B _).2 ((arrObj_st _ _ _).2 fun x e hx he => ?_)
  rw [(TObj_isFO B hB e).1 he, pr_tp_left]
  have key : contrR (pullDT (A := AF (.arr A B)) (B := (AF A).prod (AF B)) (ajoin A B)
      (outC c σ σR)) dlt = dlt := by
    funext i i'
    obtain ⟨i₁, i₂⟩ := i
    obtain ⟨i₁', i₂'⟩ := i'
    obtain rfl : i₂ = i₂' := basis_eq_of_nil eA _ _
    show pr (slice _ _ _) dlt = _
    rw [pr_dlt, AF_sum]
    have hU := iso_trace (xs := A.ports true ++ B.ports false) (ys := A.ports false ++ B.ports true)
      c.denote (denote_unitary c).1 σR (by rw [← hR, pr_dlt]; rfl)
      (append (xs := A.ports true) i₁ n₀) (append (xs := A.ports true) i₁' n₀)
    rw [bsum_append, bsum_of_nil eA i₂] at hU
    refine Eq.trans ?_ (hU.trans ?_)
    · unfold asum
      refine bsum_congr fun p => ?_
      rw [bsum_of_nil eB n₀]
      show outC c σ σR _ _ = _
      rw [outC_nil]
      rfl
    · by_cases h : i₁ = i₁' <;> simp [dlt, h, Basis.append_inj]
  rw [key]
  exact ((TObj_isFO A hA).st_iff x).1 hx

/-- The routing of `castCore` (as in `castV_spec`, without the quantum side conditions). -/
theorem castCore_apply (a b : Ty) (h : a.norm = b.norm) (ρ : CAsn []) (β : Asn (.arr a b)) :
    ((castCore a b h).denote : Mat K _ _) (outState [] (.arr a b) ρ β)
        (inState [] (.arr a b) ρ β) =
      if Basis.flat (split β.1).2 = Basis.flat (split β.2).1 ∧
          Basis.flat (split β.1).1 = Basis.flat (split β.2).2 then 1 else 0 := by
  have hx : Basis.flat (inState [] (.arr a b) ρ β) =
      Basis.flat (split β.2).1 * (b.ports false).prod + Basis.flat (split β.2).2 :=
    Basis.flat_split (xs := a.ports true) (ys := b.ports false) β.2
  have hy : Basis.flat (outState [] (.arr a b) ρ β) =
      Basis.flat (split β.1).1 * (a.ports true).prod + Basis.flat (split β.1).2 := by
    refine (Basis.flat_split (xs := a.ports false) (ys := b.ports true) β.1).trans ?_
    rw [Ty.ports_prod_of_norm h true]
  have hR := (Routes.regroup (xs := inputs [] (.arr a b))
      (ys := [(a.ports true).prod, (b.ports false).prod])
      (by simp [inputs, ctxPorts, Ty.ports, List.prod_append])).comp
    ((Routes.bswap (xs := [(a.ports true).prod]) (ys := [(b.ports false).prod])).comp
      (Routes.regroup (ys := outputs [] (.arr a b))
        (by simp [outputs, ctxPorts, Ty.ports, List.prod_append, Ty.ports_prod_of_norm h])))
  refine (hR.apply (K := K) _ _).trans ?_
  simp only [Basis.regroup_eq_iff]
  generalize hu : Basis.regroup _ (inState [] (.arr a b) ρ β) = u
  obtain ⟨u₁, u₂, ⟨⟩⟩ := u
  have hu' := Basis.regroup_eq_iff.mp hu
  rw [Basis.flat_pair, hx] at hu'
  rw [show Basis.flat (Basis.bswap (xs := [(a.ports true).prod]) (ys := [(b.ports false).prod])
      (u₁, (u₂, ()))) = u₂.val * (a.ports true).prod + u₁.val from Basis.flat_pair _ _ _, hy]
  have hA := Basis.flat_lt (split β.2).1
  have hB := Basis.flat_lt (split β.2).2
  have hC := Basis.flat_lt (split β.1).1
  have hD := Basis.flat_lt (split β.1).2
  obtain ⟨e₁, e₂⟩ := mul_add_inj hB u₂.isLt hu'
  have hD' := Nat.lt_of_lt_of_eq hD (Ty.ports_prod_of_norm h true).symm
  have key : (u₂.val * (a.ports true).prod + u₁.val =
      Basis.flat (split β.1).1 * (a.ports true).prod + Basis.flat (split β.1).2) ↔
      (Basis.flat (split β.1).2 = Basis.flat (split β.2).1 ∧
        Basis.flat (split β.1).1 = Basis.flat (split β.2).2) := by
    constructor
    · intro e
      obtain ⟨h1, h2⟩ := mul_add_inj u₁.isLt hD' e
      exact ⟨by omega, by omega⟩
    · rintro ⟨h1, h2⟩
      rw [← e₁, ← e₂, ← h1, ← h2]
  exact ite_congr (propext key) (fun _ => rfl) (fun _ => rfl)

end

/-- The regrouping `Asn b → Asn a` of a cast `a → b` (as in `St_cast`). -/
def castPre (a b : Ty) (h : a.norm = b.norm) (j : (AF b).T) : (AF a).T :=
  (Basis.regroup (Ty.ports_prod_of_norm h true).symm j.1,
    Basis.regroup (Ty.ports_prod_of_norm h false).symm j.2)

theorem castPre_iff (a b : Ty) (h : a.norm = b.norm) (i : (AF a).T) (j : (AF b).T) :
    (Basis.flat j.1 = Basis.flat i.1 ∧ Basis.flat i.2 = Basis.flat j.2) ↔ i = castPre a b h j := by
  obtain ⟨i₁, i₂⟩ := i
  simp only [castPre, Prod.mk.injEq]
  rw [eq_comm (a := i₁), eq_comm (a := i₂), Basis.regroup_eq_iff, Basis.regroup_eq_iff]
  exact and_congr Iff.rfl eq_comm

/-- The condition of `castCore_apply` on `ajoin a b (i, j)`. -/
theorem castCond (a b : Ty) (h : a.norm = b.norm) (i : (AF a).T) (j : (AF b).T) :
    (Basis.flat (split (ajoin a b (i, j)).1).2 = Basis.flat (split (ajoin a b (i, j)).2).1 ∧
      Basis.flat (split (ajoin a b (i, j)).1).1 = Basis.flat (split (ajoin a b (i, j)).2).2) ↔
      i = castPre a b h j := by
  simp only [ajoin, Basis.split_append]
  exact castPre_iff a b h i j

theorem ite_mul_star_iff {K : Type} [Scalar K] {p q p' q' : Prop} [Decidable p] [Decidable q]
    [Decidable p'] [Decidable q'] (h₁ : p ↔ p') (h₂ : q ↔ q') :
    (if p then (1 : K) else 0) * star (if q then (1 : K) else 0) =
      (if p' then 1 else 0) * (if q' then 1 else 0) := by
  by_cases hp : p' <;> by_cases hq : q' <;> simp [hp, hq, h₁, h₂]

end LeafRulesAux

open LeafRulesAux

section
variable {K : Type} [Scalar K] [CliffordT K]

theorem causC_varV (a : Ty) : CausC K (Compiled.varV a).circ := by
  intro σ σR hR
  have hch := ch_ofCore (Compiled.varV a) _ rfl (fun ρ β => if β = ρ.1 then 1 else 0)
    (fun ρ β => by
      refine (shuffle_apply _ _ _ _ _ _).trans ?_
      rw [shuffleFn_eq (xs := inputs [a] a) (ys := outputs [a] a)
        (y := append (append β.2 ()) ρ.1.1) (ρ.1.1, β.2, ())
        (by simp only [inState, CAsn.inB]; flat_arith) (by flat_arith)]
      simp only [outState, CAsn.outB]
      dsimp only [ctxPorts, outputs]
      simp only [Basis.append_inj, Prod.ext_iff]
      by_cases h1 : β.1 = ρ.1.1 <;> by_cases h2 : β.2 = ρ.1.2 <;> simp [h1, h2, eq_comm])
    σR hR
  have e : outC (Compiled.varV a).circ σ σR = σ.1.1 := by
    funext β β'
    rw [outC_apply, CF_sum_one]
    refine Eq.trans (FT.sum_congr _ fun y => CF_sum_one a _) ?_
    refine sum2_delta _ (fun y y' => σ.1.1 y y') β β' fun y y' => ?_
    show ch (Compiled.varV a).circ σR ((y, ()), β) ((y', ()), β') * (σ.1.1 y y' * 1) = _
    rw [hch]
    show (if β = y then (1 : K) else 0) * star (if β' = y' then (1 : K) else 0) *
      (σ.1.1 y y' * 1) = _
    by_cases h1 : y = β <;> by_cases h2 : y' = β'
    · subst h1; subst h2; simp
    · subst h1; simp [h2, Ne.symm h2]
    · subst h2; simp [h1, Ne.symm h1]
    · simp [h1, Ne.symm h1, Ne.symm h2]
  rw [e]; exact σ.1.2

theorem causC_unitV : CausC K Compiled.unitV.circ := by
  intro σ σR hR
  have hid : ∀ (y x : Basis []), ((Circuit.id []).denote : Mat K [] []) y x = 1 := by
    intro y x; cases y; cases x; simp [Mat.id_apply]
  have hch := ch_ofCore Compiled.unitV _ rfl (fun _ _ => 1)
    (fun _ _ => hid _ _) σR hR
  show pr (outC Compiled.unitV.circ σ σR) dlt = 1
  rw [pr_dlt]
  show (outC Compiled.unitV.circ σ σR ((), ()) ((), ()) + 0) = 1
  rw [outC_nil, hch]
  simp

theorem causC_gateV (g : Gate) : CausC K (Compiled.gateV g).circ :=
  have hg : g.ty.fo = true := by cases g <;> rfl
  causC_closedFO hg hg _

theorem causC_injV (n N : Nat) (hn : 0 < n) (h : n ≤ N) :
    CausC K (Compiled.injV n N hn h).circ :=
  causC_closedFO rfl rfl _

theorem causC_castV (a b : Ty) (h : a.norm = b.norm) : CausC K (Compiled.castV a b h).circ := by
  intro σ σR hR
  have hch := ch_ofCore (Compiled.castV a b h) _ rfl _
    (fun ρ β => castCore_apply a b h ρ β) σR hR
  refine (St_arr a b _).2 ((arrObj_st _ _ _).2 fun x e hx he => ?_)
  have hE : ∀ i j i' j', pullDT (A := AF (.arr a b)) (B := (AF a).prod (AF b)) (ajoin a b)
      (outC (Compiled.castV a b h).circ σ σR) (i, j) (i', j') =
      (if i = castPre a b h j then 1 else 0) * (if i' = castPre a b h j' then 1 else 0) := by
    intro i j i' j'
    show outC _ σ σR _ _ = _
    rw [outC_nil, hch]
    exact ite_mul_star_iff (castCond a b h i j) (castCond a b h i' j')
  rw [pr_prod']
  refine Eq.trans (FT.sum_congr _ fun j => FT.sum_congr _ fun j' => ?_)
    ((TObj b).pair (St_cast a b h x hx) he)
  refine sum2_delta _ (fun i i' => x i i' * e j j') (castPre a b h j) (castPre a b h j')
    fun i i' => ?_
  show x i i' * e j j' * pullDT (A := AF (.arr a b)) (B := (AF a).prod (AF b)) (ajoin a b)
      (outC (Compiled.castV a b h).circ σ σR) (i, j) (i', j') = _
  rw [hE]
  by_cases h₀ : i = castPre a b h j <;> by_cases h₁ : i' = castPre a b h j' <;> simp [h₀, h₁]

end

end Caus
end Qif
