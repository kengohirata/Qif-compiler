import QifProof.Causal.Iso

/-!
# Causality of the reshaping rules (T9)

Each reshaping combinator (`exch`, `λ`, `await`, `expose`, `assocL/R`, `interch`) preserves
causality.

* `RulesAux.ch_reshape`: the kernel of a reshaped circuit (arbitrary work state) is the kernel of
  the original circuit read along the routing bijection of `reshape_spec`.
* Exchanges act on context states (`RulesAux.actS`) compatibly with their action on context
  assignments, and that action is a bijection (`RulesAux.exInv`), so the context sums can be
  reindexed.
* `λ`: pairing the output with a product `x ⊠ e` gives the pairing of the premise's output
  (on the extended context states) with `e`.
* The relabellings reduce to the inclusions of `QifProof/Causal/Iso.lean`.
-/

namespace Qif
namespace Caus

open Basis (split append)
open Circuit

namespace RulesAux

/-! ## Exchanges on context states -/

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- Pull context states of the target context back to the source context. -/
def actS : {Γ Δ : Ctx} → Exchange Γ Δ → CStates K Δ → CStates K Γ
  | _, _, .refl, σ => σ
  | _, _, .swap, σ => (σ.2.1, (σ.1, σ.2.2))
  | _, _, .keep e, σ => (σ.1, actS e σ.2)
  | _, _, .comp e₁ e₂, σ => actS e₁ (actS e₂ σ)

theorem eval_actS : {Γ Δ : Ctx} → (e : Exchange Γ Δ) → (σ : CStates K Δ) → (ρ ρ' : CAsn Δ) →
    (actS e σ).eval (e.act ρ) (e.act ρ') = σ.eval ρ ρ'
  | _, _, .refl, _, _, _ => rfl
  | _, _, .swap, (x, (y, σ)), (p, (q, ρ)), (p', (q', ρ')) => by
    show y.1 q q' * (x.1 p p' * σ.eval ρ ρ') = x.1 p p' * (y.1 q q' * σ.eval ρ ρ')
    grind
  | _, _, .keep e, (x, σ), (p, ρ), (p', ρ') => by
    show x.1 p p' * (actS e σ).eval (e.act ρ) (e.act ρ') = x.1 p p' * σ.eval ρ ρ'
    rw [eval_actS e σ ρ ρ']
  | _, _, .comp e₁ e₂, σ, ρ, ρ' => by
    show (actS e₁ (actS e₂ σ)).eval (e₁.act (e₂.act ρ)) (e₁.act (e₂.act ρ')) = _
    rw [eval_actS e₁, eval_actS e₂]

end

/-- The inverse of the action of an exchange on context assignments. -/
def exInv : {Γ Δ : Ctx} → Exchange Γ Δ → CAsn Γ → CAsn Δ
  | _, _, .refl, ρ => ρ
  | _, _, .swap, ρ => (ρ.2.1, (ρ.1, ρ.2.2))
  | _, _, .keep e, ρ => (ρ.1, exInv e ρ.2)
  | _, _, .comp e₁ e₂, ρ => exInv e₂ (exInv e₁ ρ)

theorem act_exInv : {Γ Δ : Ctx} → (e : Exchange Γ Δ) → (ρ : CAsn Γ) → e.act (exInv e ρ) = ρ
  | _, _, .refl, _ => rfl
  | _, _, .swap, _ => rfl
  | _, _, .keep e, ρ => by
    show (ρ.1, e.act (exInv e ρ.2)) = ρ
    rw [act_exInv e]
  | _, _, .comp e₁ e₂, ρ => by
    show e₁.act (e₂.act (exInv e₂ (exInv e₁ ρ))) = ρ
    rw [act_exInv e₂, act_exInv e₁]

theorem exInv_act : {Γ Δ : Ctx} → (e : Exchange Γ Δ) → (ρ : CAsn Δ) → exInv e (e.act ρ) = ρ
  | _, _, .refl, _ => rfl
  | _, _, .swap, _ => rfl
  | _, _, .keep e, ρ => by
    show (ρ.1, exInv e (e.act ρ.2)) = ρ
    rw [exInv_act e]
  | _, _, .comp e₁ e₂, ρ => by
    show exInv e₂ (exInv e₁ (e₁.act (e₂.act ρ))) = ρ
    rw [exInv_act e₁, exInv_act e₂]

/-- Sums over an extended context. -/
theorem CF_cons_sum {K : Type} [Lean.Grind.CommRing K] (a : Ty) (Γ : Ctx)
    (f : (CF (a :: Γ)).T → K) :
    (CF (a :: Γ)).sum f = (AF a).sum (fun α => (CF Γ).sum (fun ρ => f (α, ρ))) :=
  FT.sum_prod (AF a) (CF Γ) f

theorem mul_swap_right {K : Type} [Lean.Grind.CommRing K] (A B C : K) :
    A * B * C = A * (C * B) := by
  grind

/-! ## Kernels of reshaped circuits -/

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- **Reshaping, arbitrary work.**  The kernel of a circuit routed before and after (the circuit
of `Compiled.reshape`) is the kernel of the original circuit read along the routing bijection `f`
(the hypotheses of `reshape_spec'`). -/
theorem ch_reshape {Γ Δ : Ctx} {a b : Ty} (v : Compiled Γ a)
    (pre : Circuit (inputs Δ b) (inputs Γ a)) (post : Circuit (outputs Γ a) (outputs Δ b))
    {σ : Basis (inputs Δ b) → Basis (inputs Γ a)} {π : Basis (outputs Γ a) → Basis (outputs Δ b)}
    (hpre : ∃ τ, Routes pre σ τ) (hpost : ∃ κ, Routes post π κ)
    (f : CAsn Δ → Asn b → CAsn Γ × Asn a)
    (hX : ∀ ρ β, σ (inState Δ b ρ β) = inState Γ a (f ρ β).1 (f ρ β).2)
    (hY : ∀ ρ β, π (outState Γ a (f ρ β).1 (f ρ β).2) = outState Δ b ρ β)
    (σR : DT K (FT.fin v.r)) (ρ ρ' : CAsn Δ) (β β' : Asn b) :
    ch (Circuit.par pre (Circuit.id [v.r]) ⨾ v.circ ⨾ Circuit.par post (Circuit.id [v.s])) σR
        (ρ, β) (ρ', β') = ch v.circ σR (f ρ β) (f ρ' β') := by
  obtain ⟨_, hpre⟩ := hpre
  obtain ⟨_, hpost⟩ := hpost
  have key : ∀ (ρ : CAsn Δ) (β : Asn b) (w : Fin v.s) (z : Fin v.r),
      ((Circuit.par pre (Circuit.id [v.r]) ⨾ v.circ ⨾ Circuit.par post (Circuit.id [v.s])).denote :
          Mat K (inputs Δ b ++ [v.r]) (outputs Δ b ++ [v.s]))
          (append (outState Δ b ρ β) (w, ())) (append (inState Δ b ρ β) (z, ())) =
        (v.circ.denote : Mat K (inputs Γ a ++ [v.r]) (outputs Γ a ++ [v.s]))
          (append (outState Γ a (f ρ β).1 (f ρ β).2) (w, ()))
          (append (inState Γ a (f ρ β).1 (f ρ β).2) (z, ())) := by
    intro ρ β w z
    rw [reshape_core_apply v.circ pre post hpre hpost _ _ _ (hY ρ β) w z, hX]
  simp only [ch, key]

theorem ch_exchV {Γ Δ : Ctx} {a : Ty} (e : Exchange Γ Δ) (v : Compiled Γ a)
    (σR : DT K (FT.fin (Compiled.exchV e v).r)) (ρ ρ' : CAsn Δ) (β β' : Asn a) :
    ch (Compiled.exchV e v).circ σR (ρ, β) (ρ', β') =
      ch v.circ σR (e.act ρ, β) (e.act ρ', β') := by
  obtain ⟨σ₁, τ₁, h₁, hσ₁⟩ := routeExch_routes true e
  obtain ⟨σ₂, τ₂, h₂, hσ₂⟩ := routeExch_routes false e
  refine ch_reshape v _ _ ⟨_, h₁.adjoint.par Routes.id⟩ ⟨_, h₂.par Routes.id⟩
    (fun ρ β => (e.act ρ, β)) (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' β β'
  · simp only [inState, Basis.split_append]
    rw [show CAsn.inB Δ ρ = σ₁ (CAsn.pB true Γ (e.act ρ)) from (hσ₁ ρ).symm, h₁.inv_l]
    rfl
  · simp only [outState, Basis.split_append]
    rw [show CAsn.outB Γ (e.act ρ) = CAsn.pB false Γ (e.act ρ) from rfl, hσ₂ ρ]
    rfl

theorem ch_lamV {Γ : Ctx} {a b : Ty} (v : Compiled (a :: Γ) b)
    (σR : DT K (FT.fin (Compiled.lamV v).r)) (ρ ρ' : CAsn Γ) (α α' : Asn a) (γ γ' : Asn b) :
    ch (Compiled.lamV v).circ σR (ρ, ajoin a b (α, γ)) (ρ', ajoin a b (α', γ')) =
      ch v.circ σR ((α, ρ), γ) ((α', ρ'), γ') := by
  refine (ch_reshape v _ _ (shuffle_routes _ _ _ _) (shuffle_routes _ _ _ _)
    (fun ρ (β : Asn (.arr a b)) =>
      ((((split β.2).1, (split β.1).1), ρ), ((split β.1).2, (split β.2).2)))
    (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' (ajoin a b (α, γ)) (ajoin a b (α', γ'))).trans ?_
  · refine shuffleFn_eq (CAsn.inB Γ ρ, (split β.2).1, (split β.2).2, ()) ?_ ?_
    · have := Basis.flat_split (xs := a.ports true) (ys := b.ports false) β.2
      dsimp only [inState]; flat_arith
    · dsimp only [inState]; flat_arith
  · refine shuffleFn_eq ((split β.1).1, CAsn.outB Γ ρ, (split β.1).2, ()) ?_ ?_
    · dsimp only [outState]; flat_arith
    · have := Basis.flat_split (xs := a.ports false) (ys := b.ports true) β.1
      dsimp only [outState]; flat_arith
  · show ch v.circ σR (((asplit a b (ajoin a b (α, γ))).1, ρ), (asplit a b (ajoin a b (α, γ))).2)
      (((asplit a b (ajoin a b (α', γ'))).1, ρ'), (asplit a b (ajoin a b (α', γ'))).2) = _
    rw [asplit_ajoin, asplit_ajoin]

theorem ch_exposeV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.arr a (.seq b c)))
    (σR : DT K (FT.fin (Compiled.exposeV v).r)) (ρ ρ' : CAsn Γ)
    (β β' : Asn (.seq (.arr a b) c)) :
    ch (Compiled.exposeV v).circ σR (ρ, β) (ρ', β') =
      ch v.circ σR (ρ, (Basis.assoc β.1, Basis.assoc β.2))
        (ρ', (Basis.assoc β'.1, Basis.assoc β'.2)) := by
  refine ch_reshape v _ _ ⟨_, Routes.recast _⟩ ⟨_, Routes.recast _⟩
    (fun ρ (β : Asn (.seq (.arr a b) c)) => (ρ, (Basis.assoc β.1, Basis.assoc β.2)))
    (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' β β'
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.1
    dsimp only [outState]; flat_arith

theorem ch_assocLV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.seq (.seq a b) c))
    (σR : DT K (FT.fin (Compiled.assocLV v).r)) (ρ ρ' : CAsn Γ)
    (β β' : Asn (.seq a (.seq b c))) :
    ch (Compiled.assocLV v).circ σR (ρ, β) (ρ', β') =
      ch v.circ σR (ρ, (Basis.unassoc β.1, Basis.unassoc β.2))
        (ρ', (Basis.unassoc β'.1, Basis.unassoc β'.2)) := by
  refine ch_reshape v _ _ ⟨_, Routes.recast _⟩ ⟨_, Routes.recast _⟩
    (fun ρ (β : Asn (.seq a (.seq b c))) => (ρ, (Basis.unassoc β.1, Basis.unassoc β.2)))
    (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' β β'
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_unassoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_unassoc β.1
    dsimp only [outState]; flat_arith

theorem ch_assocRV {Γ : Ctx} {a b c : Ty} (v : Compiled Γ (.seq a (.seq b c)))
    (σR : DT K (FT.fin (Compiled.assocRV v).r)) (ρ ρ' : CAsn Γ)
    (β β' : Asn (.seq (.seq a b) c)) :
    ch (Compiled.assocRV v).circ σR (ρ, β) (ρ', β') =
      ch v.circ σR (ρ, (Basis.assoc β.1, Basis.assoc β.2))
        (ρ', (Basis.assoc β'.1, Basis.assoc β'.2)) := by
  refine ch_reshape v _ _ ⟨_, Routes.recast _⟩ ⟨_, Routes.recast _⟩
    (fun ρ (β : Asn (.seq (.seq a b) c)) => (ρ, (Basis.assoc β.1, Basis.assoc β.2)))
    (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' β β'
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.2
    dsimp only [inState]; flat_arith
  · rw [Basis.regroup_eq_iff]; have := Basis.flat_assoc β.1
    dsimp only [outState]; flat_arith

theorem ch_interchV {Γ : Ctx} {a b c d : Ty} (v : Compiled Γ (.tensor (.seq a c) (.seq b d)))
    (σR : DT K (FT.fin (Compiled.interchV v).r)) (ρ ρ' : CAsn Γ)
    (β β' : Asn (.seq (.tensor a b) (.tensor c d))) :
    ch (Compiled.interchV v).circ σR (ρ, β) (ρ', β') =
      ch v.circ σR (ρ, (Basis.mid β.1, Basis.mid β.2)) (ρ', (Basis.mid β'.1, Basis.mid β'.2)) := by
  refine ch_reshape v _ _ (shuffle_routes _ _ _ _) (shuffle_routes _ _ _ _)
    (fun ρ (β : Asn (.seq (.tensor a b) (.tensor c d))) => (ρ, (Basis.mid β.1, Basis.mid β.2)))
    (fun ρ β => ?_) (fun ρ β => ?_) σR ρ ρ' β β'
  · obtain ⟨p, n⟩ := β
    obtain ⟨n₁, n₂, rfl⟩ : ∃ (x : Basis (a.ports false ++ b.ports false))
        (y : Basis (c.ports false ++ d.ports false)), n = append x y :=
      ⟨_, _, (Basis.append_split n).symm⟩
    obtain ⟨n₁₁, n₁₂, rfl⟩ : ∃ (x : Basis (a.ports false)) (y : Basis (b.ports false)),
        n₁ = append x y := ⟨_, _, (Basis.append_split n₁).symm⟩
    obtain ⟨n₂₁, n₂₂, rfl⟩ : ∃ (x : Basis (c.ports false)) (y : Basis (d.ports false)),
        n₂ = append x y := ⟨_, _, (Basis.append_split n₂).symm⟩
    refine shuffleFn_eq (CAsn.inB Γ ρ, n₁₁, n₁₂, n₂₁, n₂₂, ()) ?_ ?_
    · dsimp only [inState]; flat_arith
    · dsimp only [inState]; rw [Basis.mid_append]; flat_arith
  · obtain ⟨p, n⟩ := β
    obtain ⟨p₁, p₂, rfl⟩ : ∃ (x : Basis (a.ports true ++ b.ports true))
        (y : Basis (c.ports true ++ d.ports true)), p = append x y :=
      ⟨_, _, (Basis.append_split p).symm⟩
    obtain ⟨p₁₁, p₁₂, rfl⟩ : ∃ (x : Basis (a.ports true)) (y : Basis (b.ports true)),
        p₁ = append x y := ⟨_, _, (Basis.append_split p₁).symm⟩
    obtain ⟨p₂₁, p₂₂, rfl⟩ : ∃ (x : Basis (c.ports true)) (y : Basis (d.ports true)),
        p₂ = append x y := ⟨_, _, (Basis.append_split p₂).symm⟩
    refine shuffleFn_eq (CAsn.outB Γ ρ, p₁₁, p₂₁, p₁₂, p₂₂, ()) ?_ ?_
    · dsimp only [outState]; rw [Basis.mid_append]; flat_arith
    · dsimp only [outState]; flat_arith

end

end RulesAux

open RulesAux

section
variable {K : Type} [Scalar K] [CliffordT K]

theorem causC_exchV {Γ Δ : Ctx} {a : Ty} (e : Exchange Γ Δ) {v : Compiled Γ a}
    (hv : CausC K v.circ) : CausC K (Compiled.exchV e v).circ := by
  intro σ σR hR
  have h : outC (Compiled.exchV e v).circ σ σR = outC v.circ (actS e σ) σR := by
    funext β β'
    refine ((outC_apply _ σ σR β β').trans ?_).trans (outC_apply v.circ (actS e σ) σR β β').symm
    refine Eq.symm ((FT.sum_bij (CF Δ) (CF Γ) e.act (exInv e) (exInv_act e) (act_exInv e)
      _).trans (FT.sum_congr _ fun ρ => ?_))
    refine (FT.sum_bij (CF Δ) (CF Γ) e.act (exInv e) (exInv_act e) (act_exInv e) _).trans
      (FT.sum_congr _ fun ρ' => ?_)
    exact congr (congrArg HMul.hMul (ch_exchV e v σR ρ ρ' β β').symm) (eval_actS e σ ρ ρ')
  rw [h]
  exact hv _ σR hR

theorem causC_lamV {Γ : Ctx} {a b : Ty} {v : Compiled (a :: Γ) b} (hv : CausC K v.circ) :
    CausC K (Compiled.lamV v).circ := by
  intro σ σR hR
  refine (St_arr a b _).2 ((arrObj_st _ _ _).2 fun x e hx he => ?_)
  refine Eq.trans ?_ ((TObj b).pair (hv ((⟨x, hx⟩, σ) : CStates K (a :: Γ)) σR hR) he)
  rw [pr_tp_right, pr_comm]
  congr 1
  funext γ γ'
  simp only [contrL, sliceR, pullDT, pr]
  refine Eq.trans ?_ (outC_apply v.circ ((⟨x, hx⟩, σ) : CStates K (a :: Γ)) σR γ γ').symm
  refine Eq.trans ?_ (CF_cons_sum a Γ _).symm
  refine FT.sum_congr _ fun α => ?_
  refine Eq.trans ?_ (FT.sum_congr _ fun ρ => (CF_cons_sum a Γ _).symm)
  refine Eq.trans ?_ (FT.sum_comm _ _ _)
  refine FT.sum_congr _ fun α' => ?_
  refine (congrArg (· * x α α') (outC_apply _ σ σR _ _)).trans ?_
  refine (FT.sum_mul_right _ _ _).trans (FT.sum_congr _ fun ρ => ?_)
  refine (FT.sum_mul_right _ _ _).trans (FT.sum_congr _ fun ρ' => ?_)
  refine (congrArg (· * σ.eval ρ ρ' * x α α') (ch_lamV v σR ρ ρ' α α' γ γ')).trans ?_
  exact mul_swap_right _ _ _

theorem causC_awaitV {Γ : Ctx} {a b : Ty} (ha : a.fo = true) {v : Compiled Γ (.seq a b)}
    (hv : CausC K v.circ) : CausC K (Compiled.awaitV v).circ :=
  fun σ σR hR => St_await a b ha _ (hv σ σR hR)

theorem causC_exposeV {Γ : Ctx} {a b c : Ty} (hc : c.fo = true)
    {v : Compiled Γ (.arr a (.seq b c))} (hv : CausC K v.circ) :
    CausC K (Compiled.exposeV v).circ := by
  intro σ σR hR
  have h : outC (Compiled.exposeV v).circ σ σR = fun β β' =>
      outC v.circ σ σR (Basis.assoc β.1, Basis.assoc β.2) (Basis.assoc β'.1, Basis.assoc β'.2) := by
    funext β β'
    refine (outC_apply _ σ σR β β').trans (Eq.trans ?_ (outC_apply v.circ σ σR _ _).symm)
    exact FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' =>
      congrArg (· * σ.eval ρ ρ') (ch_exposeV v σR ρ ρ' β β')
  rw [h]
  exact St_expose a b c hc _ (hv σ σR hR)

theorem causC_assocLV {Γ : Ctx} {a b c : Ty} {v : Compiled Γ (.seq (.seq a b) c)}
    (hv : CausC K v.circ) : CausC K (Compiled.assocLV v).circ := by
  intro σ σR hR
  have h : outC (Compiled.assocLV v).circ σ σR = fun β β' =>
      outC v.circ σ σR (Basis.unassoc β.1, Basis.unassoc β.2)
        (Basis.unassoc β'.1, Basis.unassoc β'.2) := by
    funext β β'
    refine (outC_apply _ σ σR β β').trans (Eq.trans ?_ (outC_apply v.circ σ σR _ _).symm)
    exact FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' =>
      congrArg (· * σ.eval ρ ρ') (ch_assocLV v σR ρ ρ' β β')
  rw [h]
  exact St_assocL a b c _ (hv σ σR hR)

theorem causC_assocRV {Γ : Ctx} {a b c : Ty} {v : Compiled Γ (.seq a (.seq b c))}
    (hv : CausC K v.circ) : CausC K (Compiled.assocRV v).circ := by
  intro σ σR hR
  have h : outC (Compiled.assocRV v).circ σ σR = fun β β' =>
      outC v.circ σ σR (Basis.assoc β.1, Basis.assoc β.2) (Basis.assoc β'.1, Basis.assoc β'.2) := by
    funext β β'
    refine (outC_apply _ σ σR β β').trans (Eq.trans ?_ (outC_apply v.circ σ σR _ _).symm)
    exact FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' =>
      congrArg (· * σ.eval ρ ρ') (ch_assocRV v σR ρ ρ' β β')
  rw [h]
  exact St_assocR a b c _ (hv σ σR hR)

theorem causC_interchV {Γ : Ctx} {a b c d : Ty} {v : Compiled Γ (.tensor (.seq a c) (.seq b d))}
    (hv : CausC K v.circ) : CausC K (Compiled.interchV v).circ := by
  intro σ σR hR
  have h : outC (Compiled.interchV v).circ σ σR = fun β β' =>
      outC v.circ σ σR (Basis.mid β.1, Basis.mid β.2) (Basis.mid β'.1, Basis.mid β'.2) := by
    funext β β'
    refine (outC_apply _ σ σR β β').trans (Eq.trans ?_ (outC_apply v.circ σ σR _ _).symm)
    exact FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' =>
      congrArg (· * σ.eval ρ ρ') (ch_interchV v σR ρ ρ' β β')
  rw [h]
  exact St_interch a b c d _ (hv σ σR hR)

end

end Caus
end Qif
