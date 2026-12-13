import QifProof.Causal.Iso

/-!
# Causality of parallel composition, coherent control and the cut consumers (T9)

* `causC_pairV`, `causC_seqV`, `causC_letUnitV`: parallel composition preserves causality.
* `causC_muxV`: coherent control of two causal arms by a causal qubit is causal.
* `causC_letPairQ`, `causC_letSeqQ`: the curried consumers of `let x ⊗ y` and `let x ◁ y`
  (circuits of shape `Γ₂ ⊢ (A ⊗ B) ⊸ C` and `Γ₂ ⊢ (A ◁ B) ⊸ (C ◁ D)`) are causal.

The auxiliary lemmas (namespace `ParAux`) compute packed work kernels: a parallel composition
(and the two-body consumer of `let x ◁ y`) factorises its output along the context split, the
`mux` output is a control-weighted mixture of the arm outputs, and padding/recasting the work
register does not change the output.
-/

namespace Qif
namespace Caus

open Basis (split append)
open Circuit

namespace ParAux

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- Sums over an extended context. -/
theorem CF_cons_sum' (a : Ty) (Γ : Ctx) (f : (CF (a :: Γ)).T → K) :
    (CF (a :: Γ)).sum f = (AF a).sum (fun α => (CF Γ).sum (fun ρ => f (α, ρ))) :=
  FT.sum_prod (AF a) (CF Γ) f

/-- Pairing against a packed product work state. -/
theorem pr_packDT {a b : Nat} (σ₁ : DT K (FT.fin a)) (σ₂ : DT K (FT.fin b))
    (W : DT K (FT.fin (a * b))) :
    pr (packDT σ₁ σ₂) W =
      pr (tp σ₁ σ₂) (pullDT (A := FT.fin (a * b)) (B := (FT.fin a).prod (FT.fin b)) pk W) := by
  have hpp : pullDT (A := (FT.fin a).prod (FT.fin b)) (B := FT.fin (a * b)) unpk
      (pullDT (A := FT.fin (a * b)) (B := (FT.fin a).prod (FT.fin b)) pk W) = W :=
    pullDT_pullDT (A := FT.fin (a * b)) (B := (FT.fin a).prod (FT.fin b)) unpk pk pk_unpk W
  rw [packDT_eq]
  conv => lhs; rw [← hpp]
  exact pr_pullDT (A := (FT.fin a).prod (FT.fin b)) (B := FT.fin (a * b)) pk unpk unpk_pk pk_unpk _ _

/-- Splitting a double context sum along a split, for a factorised kernel. -/
theorem sum_split_factor {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) (σ : CStates K Γ)
    (F₁ : CAsn Γ₁ → CAsn Γ₁ → K) (F₂ : CAsn Γ₂ → CAsn Γ₂ → K) :
    (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' =>
        F₁ (s.pl ρ) (s.pl ρ') * F₂ (s.pr ρ) (s.pr ρ') * σ.eval ρ ρ')) =
      (CF Γ₁).sum (fun ρ => (CF Γ₁).sum (fun ρ' => F₁ ρ ρ' * (CStates.pl s σ).eval ρ ρ')) *
        (CF Γ₂).sum (fun ρ => (CF Γ₂).sum (fun ρ' => F₂ ρ ρ' * (CStates.pr s σ).eval ρ ρ')) := by
  rw [CF_sum_split (K := K) s]
  refine (FT.sum_congr _ fun ρ₁ => FT.sum_congr _ fun ρ₂ => CF_sum_split (K := K) s _).trans ?_
  simp only [CStates.eval_split s σ, Split.pl_join, Split.pr_join]
  rw [FT.sum_mul_sum]
  refine FT.sum_congr _ fun ρ₁ => ?_
  refine FT.sum_congr _ fun ρ₂ => ?_
  rw [FT.sum_mul_right]
  refine FT.sum_congr _ fun ρ₁' => ?_
  rw [FT.sum_mul_left]
  refine FT.sum_congr _ fun ρ₂' => ?_
  grind

end

section
variable {K : Type} [Scalar K]

/-- A double work sum of a product over a packed register factorises. -/
theorem fsum_pack_mul {a b : Nat} (A A' : Fin a → K) (B B' : Fin b → K) :
    fsum (a * b) (fun w => A (unpk w).1 * B (unpk w).2 * star (A' (unpk w).1 * B' (unpk w).2)) =
      fsum a (fun i => A i * star (A' i)) * fsum b (fun j => B j * star (B' j)) := by
  rw [← FT.sum_fin, fin_sum_pack]
  simp only [unpk_pk, star_mul']
  rw [← FT.sum_fin, ← FT.sum_fin, FT.sum_mul_sum]
  sum_congr_grind

theorem mul_star_congr {a b c d : K} (h₁ : a = c) (h₂ : b = d) : a * star b = c * star d := by
  rw [h₁, h₂]

/-- The trace of a doubled tensor over the unit type. -/
theorem pr_dlt_one (X : DT K (AF .one)) : pr X dlt = X ((), ()) ((), ()) := by
  rw [pr_dlt]
  show X ((), ()) ((), ()) + 0 = X ((), ()) ((), ())
  grind

end

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- The work kernel of a circuit with context ports, over arbitrary result port lists. -/
def wkG {Γ : Ctx} {X Y : Ports} {r s : Nat}
    (c : Circuit ((ctxPorts true Γ ++ X) ++ [r]) ((ctxPorts false Γ ++ Y) ++ [s]))
    (ρ ρ' : CAsn Γ) (x x' : Basis X) (y y' : Basis Y) (z z' : Fin r) : K :=
  fsum s (fun w => (c.denote : Mat K _ _) (append (append (CAsn.outB Γ ρ) y) (w, ()))
      (append (append (CAsn.inB Γ ρ) x) (z, ())) *
    star ((c.denote : Mat K _ _) (append (append (CAsn.outB Γ ρ') y') (w, ()))
      (append (append (CAsn.inB Γ ρ') x') (z', ()))))

theorem wkG_parallel {Γ Γ₁ Γ₂ : Ctx} (s : Split Γ Γ₁ Γ₂) {An Ap Bn Bp : Ports}
    {r₁ s₁ r₂ s₂ : Nat}
    (c₁ : Circuit ((ctxPorts true Γ₁ ++ An) ++ [r₁]) ((ctxPorts false Γ₁ ++ Ap) ++ [s₁]))
    (c₂ : Circuit ((ctxPorts true Γ₂ ++ Bn) ++ [r₂]) ((ctxPorts false Γ₂ ++ Bp) ++ [s₂]))
    (ρ ρ' : CAsn Γ) (nn nn' : Basis (An ++ Bn)) (pp pp' : Basis (Ap ++ Bp))
    (i i' : Fin r₁) (j j' : Fin r₂) :
    (wkG (parallel s c₁ c₂) ρ ρ' nn nn' pp pp' (pk (i, j)) (pk (i', j')) : K) =
      wkG c₁ (s.pl ρ) (s.pl ρ') (split nn).1 (split nn').1 (split pp).1 (split pp').1 i i' *
        wkG c₂ (s.pr ρ) (s.pr ρ') (split nn).2 (split nn').2 (split pp).2 (split pp').2 j j' := by
  unfold wkG
  conv => lhs; rw [← FT.sum_fin, fin_sum_pack]
  rw [← FT.sum_fin, ← FT.sum_fin, FT.sum_mul_sum]
  refine FT.sum_congr _ fun x => FT.sum_congr _ fun y => ?_
  rw [parallel_apply' s c₁ c₂ ρ nn pp, parallel_apply' s c₁ c₂ ρ' nn' pp', unpk_pk, unpk_pk,
    unpk_pk, star_mul']
  grind

/-- The output of a circuit whose packed work kernel factorises along a split. -/
theorem outC_parK {Γ Γ₁ Γ₂ : Ctx} {T : Ty} (s : Split Γ Γ₁ Γ₂) {r₁ s₁ r₂ s₂ : Nat}
    (c : Circuit (inputs Γ T ++ [r₁ * r₂]) (outputs Γ T ++ [s₁ * s₂])) (β β' : Asn T)
    (W₁ : CAsn Γ₁ → CAsn Γ₁ → DT K (FT.fin r₁)) (W₂ : CAsn Γ₂ → CAsn Γ₂ → DT K (FT.fin r₂))
    (hw : ∀ (ρ ρ' : CAsn Γ) (i i' : Fin r₁) (j j' : Fin r₂),
      (wk c (ρ, β) (ρ', β') (pk (i, j)) (pk (i', j')) : K) =
        W₁ (s.pl ρ) (s.pl ρ') i i' * W₂ (s.pr ρ) (s.pr ρ') j j')
    (σ : CStates K Γ) (σ₁ : DT K (FT.fin r₁)) (σ₂ : DT K (FT.fin r₂)) :
    outC c σ (packDT σ₁ σ₂) β β' =
      (CF Γ₁).sum (fun ρ => (CF Γ₁).sum (fun ρ' =>
          pr σ₁ (W₁ ρ ρ') * (CStates.pl s σ).eval ρ ρ')) *
        (CF Γ₂).sum (fun ρ => (CF Γ₂).sum (fun ρ' =>
          pr σ₂ (W₂ ρ ρ') * (CStates.pr s σ).eval ρ ρ')) := by
  have hch : ∀ ρ ρ' : CAsn Γ, ch c (packDT σ₁ σ₂) (ρ, β) (ρ', β') =
      pr σ₁ (W₁ (s.pl ρ) (s.pl ρ')) * pr σ₂ (W₂ (s.pr ρ) (s.pr ρ')) := by
    intro ρ ρ'
    rw [ch_eq_wk, pr_packDT]
    have e : pullDT (A := FT.fin (r₁ * r₂)) (B := (FT.fin r₁).prod (FT.fin r₂)) pk
        (fun z z' => (wk c (ρ, β) (ρ', β') z z' : K)) =
        tp (W₁ (s.pl ρ) (s.pl ρ')) (W₂ (s.pr ρ) (s.pr ρ')) := by
      funext p p'
      exact hw ρ ρ' p.1 p'.1 p.2 p'.2
    rw [e, pr_tp]
  rw [outC_apply]
  refine (FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' => by rw [hch]).trans ?_
  exact sum_split_factor s σ (fun ρ ρ' => pr σ₁ (W₁ ρ ρ')) (fun ρ ρ' => pr σ₂ (W₂ ρ ρ'))

/-- The output of a circuit whose packed work kernel factorises into two circuits' kernels. -/
theorem outC_par {Γ Γ₁ Γ₂ : Ctx} {T a b : Ty} (s : Split Γ Γ₁ Γ₂) {r₁ s₁ r₂ s₂ : Nat}
    (c : Circuit (inputs Γ T ++ [r₁ * r₂]) (outputs Γ T ++ [s₁ * s₂]))
    (c₁ : Circuit (inputs Γ₁ a ++ [r₁]) (outputs Γ₁ a ++ [s₁]))
    (c₂ : Circuit (inputs Γ₂ b ++ [r₂]) (outputs Γ₂ b ++ [s₂]))
    (β β' : Asn T) (γ₁ γ₁' : Asn a) (γ₂ γ₂' : Asn b)
    (hw : ∀ (ρ ρ' : CAsn Γ) (i i' : Fin r₁) (j j' : Fin r₂),
      (wk c (ρ, β) (ρ', β') (pk (i, j)) (pk (i', j')) : K) =
        wk c₁ (s.pl ρ, γ₁) (s.pl ρ', γ₁') i i' * wk c₂ (s.pr ρ, γ₂) (s.pr ρ', γ₂') j j')
    (σ : CStates K Γ) (σ₁ : DT K (FT.fin r₁)) (σ₂ : DT K (FT.fin r₂)) :
    outC c σ (packDT σ₁ σ₂) β β' =
      outC c₁ (CStates.pl s σ) σ₁ γ₁ γ₁' * outC c₂ (CStates.pr s σ) σ₂ γ₂ γ₂' :=
  outC_parK s c β β' (fun ρ ρ' z z' => wk c₁ (ρ, γ₁) (ρ', γ₁') z z')
    (fun ρ ρ' z z' => wk c₂ (ρ, γ₂) (ρ', γ₂') z z') hw σ σ₁ σ₂

/-- Causality depends only on the denotation. -/
theorem causC_of_denote {Γ : Ctx} {a : Ty} {r s : Nat}
    (c c' : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s]))
    (h : ∀ y x, (c.denote : Mat K _ _) y x = (c'.denote : Mat K _ _) y x) (hc : CausC K c) :
    CausC K c' := by
  have e : ∀ σR : DT K (FT.fin r), ch c σR = ch c' σR := fun σR => by
    funext q q'; simp only [ch, h]
  intro σ σR hR
  have := hc σ σR hR
  unfold outC at this ⊢
  rwa [e] at this

/-- A recast of the work input preserves causality. -/
theorem causC_recastIn {Γ : Ctx} {a : Ty} {r r' s : Nat}
    (h : inputs Γ a ++ [r] = inputs Γ a ++ [r'])
    (c : Circuit (inputs Γ a ++ [r']) (outputs Γ a ++ [s])) (hc : CausC K c) :
    CausC K (recast h ⨾ c) := by
  have hr : r = r' := by simpa using h
  subst hr
  refine causC_of_denote c _ (fun y x => ?_) hc
  simp only [denote_comp]
  rw [(Routes.recast _).mul_pre, Basis.regroup_self]

/-- A recast of the work output preserves causality. -/
theorem causC_recastOut {Γ : Ctx} {a : Ty} {r s s' : Nat}
    (c : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s]))
    (h : outputs Γ a ++ [s] = outputs Γ a ++ [s']) (hc : CausC K c) :
    CausC K (c ⨾ recast h) := by
  have hs : s = s' := by simpa using h
  subst hs
  refine causC_of_denote c _ (fun y x => ?_) hc
  simp only [denote_comp]
  rw [Circuit.Routes.mul_post' (Routes.recast _), Basis.regroup_self]

/-- Entries of a padded circuit. -/
theorem pad_apply' {X Y : Ports} {rb sb : Nat} (B : Circuit (X ++ [rb]) (Y ++ [sb])) (k : Nat)
    (y : Basis Y) (x : Basis X) (w : Fin (sb * k)) (z : Fin (rb * k)) :
    ((pad B k).denote : Mat K _ _) (append y (w, ())) (append x (z, ())) =
      (B.denote : Mat K _ _) (append y ((unpk w).1, ())) (append x ((unpk z).1, ())) *
        dlt (A := FT.fin k) (unpk w).2 (unpk z).2 := by
  simp only [pad, denote_comp]
  rw [(Routes.regroup _).mul_pre, Circuit.Routes.mul_post' (Routes.regroup _),
    regroup_append_unpk, regroup_append_unpk, denote_par, Mat.kron_apply_append]
  show _ * (Mat.id [k] : Mat K [k] [k]) ((unpk w).2, ()) ((unpk z).2, ()) = _
  rw [Mat.id_apply]
  by_cases h : (unpk w).2 = (unpk z).2 <;> simp [dlt, h]

omit [CliffordT K] in
theorem fsum_dlt_dlt {k : Nat} (j j' : Fin k) :
    fsum k (fun v => (dlt (A := FT.fin k) v j : K) * star (dlt (A := FT.fin k) v j')) =
      dlt (A := FT.fin k) j j' := by
  simp only [dlt, Mat.star_ite, star_one', star_zero, K_ite_mul, K_one_mul, K_zero_mul,
    fsum_ite_eq]

/-- The work kernel of a padded circuit. -/
theorem wk_pad {Γ : Ctx} {a : Ty} {rb sb k : Nat}
    (B : Circuit (inputs Γ a ++ [rb]) (outputs Γ a ++ [sb])) (q q' : (CF Γ).T × (AF a).T)
    (i i' : Fin rb) (j j' : Fin k) :
    (wk (pad B k) q q' (pk (i, j)) (pk (i', j')) : K) =
      wk B q q' i i' * dlt (A := FT.fin k) j j' := by
  unfold wk
  conv => lhs; rw [← FT.sum_fin, fin_sum_pack]
  rw [← fsum_dlt_dlt (K := K) j j', ← FT.sum_fin, ← FT.sum_fin, FT.sum_mul_sum]
  refine FT.sum_congr _ fun u => FT.sum_congr _ fun v => ?_
  rw [pad_apply', pad_apply', unpk_pk, unpk_pk, unpk_pk, star_mul']
  grind

/-- Padding preserves causality. -/
theorem causC_pad {Γ : Ctx} {a : Ty} {rb sb : Nat}
    (B : Circuit (inputs Γ a ++ [rb]) (outputs Γ a ++ [sb])) (k : Nat) (hB : CausC K B) :
    CausC K (pad B k) := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  have e : outC (pad B k) σ (packDT σ₁ σ₂) = outC B σ σ₁ := by
    funext β β'
    rw [outC_apply, outC_apply]
    refine FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' => ?_
    rw [ch_eq_wk, ch_eq_wk, pr_packDT]
    have e2 : pullDT (A := FT.fin (rb * k)) (B := (FT.fin rb).prod (FT.fin k)) pk
        (fun z z' => (wk (pad B k) (ρ, β) (ρ', β') z z' : K)) =
        tp (fun z z' => wk B (ρ, β) (ρ', β') z z') dlt := by
      funext p p'
      exact wk_pad B (ρ, β) (ρ', β') p.1 p'.1 p.2 p'.2
    rw [e2, pr_tp, hσ₂, K_mul_one]
  exact (congrArg (St a) e).mpr (hB σ σ₁ hσ₁)

/-- A padded arm is causal. -/
theorem causC_padArm {Γ : Ctx} {a : Ty} {rb sb : Nat} (r : Nat) (hr : rb * (r / rb) = r)
    (B : Circuit (inputs Γ a ++ [rb]) (outputs Γ a ++ [sb])) (hB : CausC K B) :
    CausC K (padArm r hr B) :=
  causC_recastIn _ _ (causC_pad B (r / rb) hB)

/-- The diagonal work kernel of the `mux` circuit, for one control value. -/
theorem wkG_muxCore {Γ Γ₀ Δ : Ctx} (sp : Split Γ Γ₀ Δ) {An Ap : Ports} {rc sc r s : Nat}
    (C : Circuit ((ctxPorts true Γ₀ ++ []) ++ [rc]) ((ctxPorts false Γ₀ ++ [2]) ++ [sc]))
    (A₀ A₁ : Circuit ((ctxPorts true Δ ++ An) ++ [r]) ((ctxPorts false Δ ++ Ap) ++ [s]))
    (ρ ρ' : CAsn Γ) (an an' : Basis An) (ap ap' : Basis Ap) (c' : Fin 2)
    (i i' : Fin rc) (j j' : Fin r) :
    (wkG (muxCore sp C A₀ A₁) ρ ρ' (append an ()) (append an' ()) (append ap (c', ()))
        (append ap' (c', ())) (pk (i, j)) (pk (i', j')) : K) =
      wkG C (sp.pl ρ) (sp.pl ρ') () () (c', ()) (c', ()) i i' *
        wkG (if c'.val = 0 then A₀ else A₁) (sp.pr ρ) (sp.pr ρ') an an' ap ap' j j' := by
  unfold wkG
  conv => lhs; rw [← FT.sum_fin, fin_sum_pack]
  rw [← FT.sum_fin, ← FT.sum_fin, FT.sum_mul_sum]
  refine FT.sum_congr _ fun u => FT.sum_congr _ fun v => ?_
  rw [muxCore_apply, muxCore_apply, unpk_pk, unpk_pk, unpk_pk, star_mul']
  by_cases hc : c'.val = 0
  · simp only [hc, ↓reduceIte]
    grind
  · simp only [hc, ↓reduceIte]
    grind

end

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- Pairing against a weighted sum of doubled tensors. -/
theorem pr_sum_left {A C : FT} (g : C.T → K) (Y : C.T → DT K A) (E : DT K A) :
    pr (fun i j => C.sum (fun k => g k * Y k i j)) E = C.sum (fun k => g k * pr (Y k) E) := by
  unfold pr
  simp only [FT.sum_mul_right, FT.sum_mul_left]
  refine (FT.sum_congr _ fun i => FT.sum_comm A C _).trans ?_
  rw [FT.sum_comm A C]
  sum_congr_grind

/-- Regrouping the sums of a two-variable context extension. -/
theorem sum_pair_ctx {A B : Ty} {Γ : Ctx} (F : (CF (A :: B :: Γ)).T → (CF (A :: B :: Γ)).T → K)
    (xa : DT K (AF A)) (xb : DT K (AF B)) (σ : CStates K Γ) :
    ((AF A).prod (AF B)).sum (fun q => ((AF A).prod (AF B)).sum (fun q' =>
      (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' =>
        F (q.1, (q.2, ρ)) (q'.1, (q'.2, ρ')) * σ.eval ρ ρ')) * (xa q.1 q'.1 * xb q.2 q'.2))) =
    (CF (A :: B :: Γ)).sum (fun ρ => (CF (A :: B :: Γ)).sum (fun ρ' =>
      F ρ ρ' * (xa ρ.1 ρ'.1 * (xb ρ.2.1 ρ'.2.1 * σ.eval ρ.2.2 ρ'.2.2)))) := by
  refine Eq.trans ?_ (CF_cons_sum' A (B :: Γ) _).symm
  refine (FT.sum_prod (AF A) (AF B) _).trans (FT.sum_congr _ fun a => ?_)
  refine Eq.trans ?_ (CF_cons_sum' B Γ _).symm
  refine FT.sum_congr _ fun b => ?_
  refine (FT.sum_prod (AF A) (AF B) _).trans ?_
  refine Eq.trans ?_ (FT.sum_congr _ fun ρ => ((CF_cons_sum' A (B :: Γ) _).trans
    (FT.sum_congr _ fun a' => CF_cons_sum' B Γ _)).symm)
  refine Eq.trans ?_ (FT.sum_comm (AF A) (CF Γ) _)
  refine FT.sum_congr _ fun a' => ?_
  refine Eq.trans ?_ (FT.sum_comm (AF B) (CF Γ) _)
  refine FT.sum_congr _ fun b' => ?_
  rw [FT.sum_mul_right]
  refine FT.sum_congr _ fun ρ => ?_
  rw [FT.sum_mul_right]
  refine FT.sum_congr _ fun ρ' => ?_
  grind

/-- **Sequential arrows.** A pair of arrow states, rearranged, is a state of the arrow
between the two sequential products. -/
theorem seq_arr {A B C D : FT} (OA : Obj K A) (OB : Obj K B) (OC : Obj K C) (OD : Obj K D)
    {x : DT K (A.prod B)} {e : DT K (C.prod D)} (hx : (seqObj OA OB).st x)
    (he : (seqObj OC OD).te e) {f : DT K (A.prod C)} {g : DT K (B.prod D)}
    (hf : (arrObj OA OC).st f) (hg : (arrObj OB OD).st g) :
    pr (tp x e) (fun p p' => f (p.1.1, p.2.1) (p'.1.1, p'.2.1) * g (p.1.2, p.2.2) (p'.1.2, p'.2.2)) =
      1 := by
  obtain ⟨φ, hφ, hxφ⟩ := hx
  obtain ⟨ψ, hψ, heψ⟩ := he
  rw [← pr_pullDT (A := (A.prod B).prod (C.prod D)) (B := (A.prod C).prod (B.prod D))
    (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2)))
    (fun _ => rfl) (fun _ => rfl)]
  show pr (pullDT (A := (A.prod B).prod (C.prod D)) (B := (A.prod C).prod (B.prod D))
    (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (tp x e)) (tp f g) = 1
  rw [pr_prod]
  have key : ∀ q q' : (A.prod C).T,
      pr (slice (pullDT (A := (A.prod B).prod (C.prod D)) (B := (A.prod C).prod (B.prod D))
        (fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))) (tp x e)) q q') (slice (tp f g) q q') =
        tp φ ψ q q' * f q q' := by
    intro q q'
    show pr (tp (slice x q.1 q'.1) (slice e q.2 q'.2)) (DT.smul (f q q') g) = _
    rw [pr_smul_right, tensor_weighted OB OD.dual (u := φ q.1 q'.1) (v := ψ q.2 q'.2)
      (fun E hE => congrFun (congrFun (hxφ E hE) q.1) q'.1)
      (fun E hE => congrFun (congrFun (heψ E hE) q.2) q'.2) g hg]
    show f q q' * (φ q.1 q'.1 * ψ q.2 q'.2) = φ q.1 q'.1 * ψ q.2 q'.2 * f q q'
    grind
  rw [FT.sum_congr _ fun q => FT.sum_congr _ fun q' => key q q']
  exact hf φ ψ hφ hψ

/-- The state of the arrow between two sequential products, from its two factors. -/
theorem st_letSeq {A B C D : Ty} (X : DT K (AF (.arr (.seq A B) (.seq C D))))
    (f : DT K ((AF A).prod (AF C))) (g : DT K ((AF B).prod (AF D)))
    (hf : (arrObj (TObj A) (TObj C)).st f) (hg : (arrObj (TObj B) (TObj D)).st g)
    (hX : ∀ (pA pA' : Asn A) (pB pB' : Asn B) (γC γC' : Asn C) (γD γD' : Asn D),
      X (ajoin (.seq A B) (.seq C D) (tjoin A B (pA, pB), tjoin C D (γC, γD)))
        (ajoin (.seq A B) (.seq C D) (tjoin A B (pA', pB'), tjoin C D (γC', γD'))) =
        f (pA, γC) (pA', γC') * g (pB, γD) (pB', γD')) :
    St (.arr (.seq A B) (.seq C D)) X := by
  refine (St_arr _ _ _).2 ((arrObj_st _ _ _).2 fun x e hx he => ?_)
  refine (pr_pullDT (A := (AF (.seq A B)).prod (AF (.seq C D)))
    (B := ((AF A).prod (AF B)).prod ((AF C).prod (AF D)))
    (fun p => (tsplit A B p.1, tsplit C D p.2)) (fun p => (tjoin A B p.1, tjoin C D p.2))
    (fun p => Prod.ext (tjoin_tsplit A B p.1) (tjoin_tsplit C D p.2))
    (fun p => Prod.ext (tsplit_tjoin A B p.1) (tsplit_tjoin C D p.2)) _ _).symm.trans ?_
  have hM : pullDT (A := (AF (.seq A B)).prod (AF (.seq C D)))
      (B := ((AF A).prod (AF B)).prod ((AF C).prod (AF D)))
      (fun p => (tjoin A B p.1, tjoin C D p.2))
      (pullDT (A := AF (.arr (.seq A B) (.seq C D))) (B := (AF (.seq A B)).prod (AF (.seq C D)))
        (ajoin (.seq A B) (.seq C D)) X) =
      fun p p' => f (p.1.1, p.2.1) (p'.1.1, p'.2.1) * g (p.1.2, p.2.2) (p'.1.2, p'.2.2) := by
    funext p p'
    exact hX p.1.1 p'.1.1 p.1.2 p'.1.2 p.2.1 p'.2.1 p.2.2 p'.2.2
  rw [hM]
  exact seq_arr (TObj A) (TObj B) (TObj C) (TObj D) ((St_seq A B x).1 hx) ((Te_seq C D e).1 he)
    hf hg

end

section
variable {K : Type} [Scalar K] [CliffordT K]

/-- A causal circuit with one more variable gives an arrow state. -/
theorem lam_st {Γ : Ctx} {a b : Ty} {r s : Nat}
    (c : Circuit (inputs (a :: Γ) b ++ [r]) (outputs (a :: Γ) b ++ [s])) (hc : CausC K c)
    (σ : CStates K Γ) (σR : DT K (FT.fin r)) (hR : pr σR dlt = 1) :
    (arrObj (TObj a) (TObj b)).st (fun p p' => (CF Γ).sum (fun ρ => (CF Γ).sum (fun ρ' =>
      ch c σR ((p.1, ρ), p.2) ((p'.1, ρ'), p'.2) * σ.eval ρ ρ'))) := by
  refine (arrObj_st _ _ _).2 fun x e hx he => ?_
  refine Eq.trans ?_ ((TObj b).pair (hc ((⟨x, hx⟩, σ) : CStates K (a :: Γ)) σR hR) he)
  rw [pr_tp_right, pr_comm]
  congr 1
  funext γ γ'
  simp only [contrL, sliceR, pr]
  refine Eq.trans ?_ (outC_apply c ((⟨x, hx⟩, σ) : CStates K (a :: Γ)) σR γ γ').symm
  refine Eq.trans ?_ (CF_cons_sum' a Γ _).symm
  refine FT.sum_congr _ fun α => ?_
  refine Eq.trans ?_ (FT.sum_congr _ fun ρ => (CF_cons_sum' a Γ _).symm)
  refine Eq.trans ?_ (FT.sum_comm _ _ _)
  refine FT.sum_congr _ fun α' => ?_
  refine (FT.sum_mul_right _ _ _).trans (FT.sum_congr _ fun ρ => ?_)
  refine (FT.sum_mul_right _ _ _).trans (FT.sum_congr _ fun ρ' => ?_)
  show ch c σR ((α, ρ), γ) ((α', ρ'), γ') * σ.eval ρ ρ' * x α α' =
    ch c σR ((α, ρ), γ) ((α', ρ'), γ') * (x α α' * σ.eval ρ ρ')
  grind

/-- Entries of the curried `let x ⊗ y` consumer, on joined assignments. -/
theorem letPairQ_apply' {Γ₂ : Ctx} {A B C : Ty} (vn : Compiled (A :: B :: Γ₂) C) (ρ : CAsn Γ₂)
    (pA : Asn A) (pB : Asn B) (γ : Asn C) (w : Fin vn.s) (z : Fin vn.r) :
    ((Compiled.letPairQ vn).denote : Mat K _ _)
        (append (outState Γ₂ (.arr (.tensor A B) C) ρ
          (ajoin (.tensor A B) C (tjoin A B (pA, pB), γ))) (w, ()))
        (append (inState Γ₂ (.arr (.tensor A B) C) ρ
          (ajoin (.tensor A B) C (tjoin A B (pA, pB), γ))) (z, ())) =
      (vn.circ.denote : Mat K _ _) (append (outState (A :: B :: Γ₂) C (pA, (pB, ρ)) γ) (w, ()))
        (append (inState (A :: B :: Γ₂) C (pA, (pB, ρ)) γ) (z, ())) := by
  have h := letPairQ_apply (K := K) vn ρ (append pA.2 pB.2) (append pA.1 pB.1) γ.1 γ.2 w z
  simp only [Basis.split_append] at h
  exact h

theorem wk_letPairQ {Γ₂ : Ctx} {A B C : Ty} (vn : Compiled (A :: B :: Γ₂) C) (ρ ρ' : CAsn Γ₂)
    (pA pA' : Asn A) (pB pB' : Asn B) (γ γ' : Asn C) (z z' : Fin vn.r) :
    (wk (Γ := Γ₂) (a := .arr (.tensor A B) C) (Compiled.letPairQ vn)
        (ρ, ajoin (.tensor A B) C (tjoin A B (pA, pB), γ))
        (ρ', ajoin (.tensor A B) C (tjoin A B (pA', pB'), γ')) z z' : K) =
      wk vn.circ ((pA, (pB, ρ)), γ) ((pA', (pB', ρ')), γ') z z' := by
  unfold wk
  rw [← FT.sum_fin, ← FT.sum_fin]
  exact FT.sum_congr _ fun w => mul_star_congr
    (letPairQ_apply' vn ρ pA pB γ w z) (letPairQ_apply' vn ρ' pA' pB' γ' w z')

/-- The state of the curried `let x ⊗ y` consumer. -/
theorem st_letPair {Γ₂ : Ctx} {A B C : Ty} {r s : Nat}
    (c : Circuit (inputs (A :: B :: Γ₂) C ++ [r]) (outputs (A :: B :: Γ₂) C ++ [s]))
    (hc : CausC K c) (σ : CStates K Γ₂) (σR : DT K (FT.fin r)) (hR : pr σR dlt = 1)
    (X : DT K (AF (.arr (.tensor A B) C)))
    (hX : ∀ (q q' : Asn A × Asn B) (γ γ' : Asn C),
      X (ajoin (.tensor A B) C (tjoin A B q, γ)) (ajoin (.tensor A B) C (tjoin A B q', γ')) =
        (CF Γ₂).sum (fun ρ => (CF Γ₂).sum (fun ρ' =>
          ch c σR ((q.1, (q.2, ρ)), γ) ((q'.1, (q'.2, ρ')), γ') * σ.eval ρ ρ'))) :
    St (.arr (.tensor A B) C) X := by
  refine (St_arr _ _ _).2 ((arrObj_st _ _ _).2 fun x e hx he => ?_)
  rw [pr_tp_left]
  refine (pr_pullDT (A := AF (.tensor A B)) (B := (AF A).prod (AF B)) (tsplit A B) (tjoin A B)
    (tjoin_tsplit A B) (tsplit_tjoin A B) x _).symm.trans ((St_tensor A B x).1 hx _ ?_)
  intro xa xb ha hb
  let P : DT K (((AF A).prod (AF B)).prod (AF C)) := fun p p' =>
    X (ajoin (.tensor A B) C (tjoin A B p.1, p.2)) (ajoin (.tensor A B) C (tjoin A B p'.1, p'.2))
  have key : contrL P (tp xa xb) =
      outC c ((⟨xa, ha⟩, (⟨xb, hb⟩, σ)) : CStates K (A :: B :: Γ₂)) σR := by
    funext γ γ'
    refine Eq.trans ?_ (sum_pair_ctx (fun ρ ρ' => ch c σR (ρ, γ) (ρ', γ')) xa xb σ)
    exact FT.sum_congr _ fun q => FT.sum_congr _ fun q' =>
      congrArg (· * (xa q.1 q'.1 * xb q.2 q'.2)) (hX q q' γ γ')
  show pr (tp xa xb) (contrR P e) = 1
  rw [← pr_tp_left, pr_tp_right, key, pr_comm]
  exact (TObj C).pair (hc _ σR hR) he

/-- Entries of the curried `let x ◁ y` consumer, on joined assignments. -/
theorem letSeqQ_apply' {Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s' : Split Γ₂ Δ Θ)
    (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) (ρ : CAsn Γ₂)
    (pA : Asn A) (pB : Asn B) (γC : Asn C) (γD : Asn D)
    (w : Fin (v₁.s * v₂.s)) (z : Fin (v₁.r * v₂.r)) :
    ((Compiled.letSeqQ s' v₁ v₂).denote : Mat K _ _)
        (append (outState Γ₂ (.arr (.seq A B) (.seq C D)) ρ
          (ajoin (.seq A B) (.seq C D) (tjoin A B (pA, pB), tjoin C D (γC, γD)))) (w, ()))
        (append (inState Γ₂ (.arr (.seq A B) (.seq C D)) ρ
          (ajoin (.seq A B) (.seq C D) (tjoin A B (pA, pB), tjoin C D (γC, γD)))) (z, ())) =
      (v₁.circ.denote : Mat K _ _) (append (outState (A :: Δ) C (pA, s'.pl ρ) γC) ((unpk w).1, ()))
          (append (inState (A :: Δ) C (pA, s'.pl ρ) γC) ((unpk z).1, ())) *
        (v₂.circ.denote : Mat K _ _)
          (append (outState (B :: Θ) D (pB, s'.pr ρ) γD) ((unpk w).2, ()))
          (append (inState (B :: Θ) D (pB, s'.pr ρ) γD) ((unpk z).2, ())) := by
  have h := letSeqQ_apply (K := K) s' v₁ v₂ ρ (append pA.2 pB.2) (append pA.1 pB.1)
    (append γC.1 γD.1) (append γC.2 γD.2) w z
  simp only [Basis.split_append] at h
  exact h

theorem wk_letSeqQ {Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s' : Split Γ₂ Δ Θ)
    (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) (ρ ρ' : CAsn Γ₂)
    (pA pA' : Asn A) (pB pB' : Asn B) (γC γC' : Asn C) (γD γD' : Asn D)
    (i i' : Fin v₁.r) (j j' : Fin v₂.r) :
    (wk (Γ := Γ₂) (a := .arr (.seq A B) (.seq C D)) (Compiled.letSeqQ s' v₁ v₂)
        (ρ, ajoin (.seq A B) (.seq C D) (tjoin A B (pA, pB), tjoin C D (γC, γD)))
        (ρ', ajoin (.seq A B) (.seq C D) (tjoin A B (pA', pB'), tjoin C D (γC', γD')))
        (pk (i, j)) (pk (i', j')) : K) =
      wk v₁.circ ((pA, s'.pl ρ), γC) ((pA', s'.pl ρ'), γC') i i' *
        wk v₂.circ ((pB, s'.pr ρ), γD) ((pB', s'.pr ρ'), γD') j j' := by
  unfold wk
  conv => lhs; rw [← FT.sum_fin, fin_sum_pack]
  rw [← FT.sum_fin, ← FT.sum_fin, FT.sum_mul_sum]
  refine FT.sum_congr _ fun u => FT.sum_congr _ fun v => ?_
  refine (mul_star_congr
    (letSeqQ_apply' s' v₁ v₂ ρ pA pB γC γD (pk (u, v)) (pk (i, j)))
    (letSeqQ_apply' s' v₁ v₂ ρ' pA' pB' γC' γD' (pk (u, v)) (pk (i', j')))).trans ?_
  simp only [unpk_pk, star_mul']
  grind

/-- The `mux` circuit of a causal control and causal arms is causal. -/
theorem causC_muxCore {Γ Γ₀ Δ : Ctx} {a : Ty} (sp : Split Γ Γ₀ Δ) {rc sc r s : Nat}
    (C : Circuit (inputs Γ₀ Q ++ [rc]) (outputs Γ₀ Q ++ [sc]))
    (A₀ A₁ : Circuit (inputs Δ a ++ [r]) (outputs Δ a ++ [s]))
    (hC : CausC K C) (h₀ : CausC K A₀) (h₁ : CausC K A₁) :
    CausC K (Γ := Γ) (a := .seq a Q) (muxCore sp C A₀ A₁) := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  have hA : ∀ c' : Fin 2, CausC K (if c'.val = 0 then A₀ else A₁) := fun c' => by
    split
    · exact h₀
    · exact h₁
  have hX : ∀ (α α' : Asn a) (κ : Asn Q),
      outC (Γ := Γ) (a := .seq a Q) (muxCore sp C A₀ A₁) σ (packDT σ₁ σ₂)
          (tjoin a Q (α, κ)) (tjoin a Q (α', κ)) =
        outC C (CStates.pl sp σ) σ₁ κ κ *
          outC (if κ.1.1.val = 0 then A₀ else A₁) (CStates.pr sp σ) σ₂ α α' :=
    fun α α' κ => outC_par sp _ C (if κ.1.1.val = 0 then A₀ else A₁)
      (tjoin a Q (α, κ)) (tjoin a Q (α', κ)) κ κ α α'
      (fun ρ ρ' i i' j j' => wkG_muxCore sp C A₀ A₁ ρ ρ' α.2 α'.2 α.1 α'.1 κ.1.1 i i' j j')
      σ σ₁ σ₂
  have hφ : contrR (pullDT (A := AF (.seq a Q)) (B := (AF a).prod (AF Q)) (tjoin a Q)
      (outC (Γ := Γ) (a := .seq a Q) (muxCore sp C A₀ A₁) σ (packDT σ₁ σ₂))) dlt =
      fun α α' => (AF Q).sum (fun κ => outC C (CStates.pl sp σ) σ₁ κ κ *
        outC (if κ.1.1.val = 0 then A₀ else A₁) (CStates.pr sp σ) σ₂ α α') := by
    funext α α'
    rw [contrR_apply, pr_dlt]
    exact FT.sum_congr _ fun κ => hX α α' κ
  have hSt : St a (fun α α' => (AF Q).sum (fun κ => outC C (CStates.pl sp σ) σ₁ κ κ *
      outC (if κ.1.1.val = 0 then A₀ else A₁) (CStates.pr sp σ) σ₂ α α')) := by
    refine ((TObj a).st_iff _).2 fun E hE => ?_
    rw [pr_sum_left]
    refine (FT.sum_congr _ fun κ => ?_).trans
      ((pr_dlt (outC C (CStates.pl sp σ) σ₁)).symm.trans (hC (CStates.pl sp σ) σ₁ hσ₁))
    rw [(TObj a).pair (hA κ.1.1 _ σ₂ hσ₂) hE, K_mul_one]
  refine (St_seq a Q _).2 ⟨_, (congrArg (St a) hφ).mpr hSt, fun π hπ => ?_⟩
  have e : π = dlt := hπ
  rw [e]

end

end ParAux

section
variable {K : Type} [Scalar K] [CliffordT K]
open ParAux

theorem causC_pairV {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ a}
    {v₂ : Compiled Γ₂ b} (h₁ : CausC K v₁.circ) (h₂ : CausC K v₂.circ) :
    CausC K (Compiled.pairV s v₁ v₂).circ := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  have hout := fun β β' => outC_par (K := K) s (Compiled.pairV s v₁ v₂).circ v₁.circ v₂.circ
    β β' (tsplit a b β).1 (tsplit a b β').1 (tsplit a b β).2 (tsplit a b β').2
    (fun ρ ρ' i i' j j' => wkG_parallel (An := a.ports false) (Bn := b.ports false)
      (Ap := a.ports true) (Bp := b.ports true) s v₁.circ v₂.circ ρ ρ' β.2 β'.2 β.1 β'.1
      i i' j j') σ σ₁ σ₂
  have e : pullDT (A := AF (.tensor a b)) (B := (AF a).prod (AF b)) (tjoin a b)
      (outC (Compiled.pairV s v₁ v₂).circ σ (packDT σ₁ σ₂)) =
      tp (outC v₁.circ (CStates.pl s σ) σ₁) (outC v₂.circ (CStates.pr s σ) σ₂) := by
    funext q q'
    refine (hout (tjoin a b q) (tjoin a b q')).trans ?_
    rw [tsplit_tjoin, tsplit_tjoin]
    rfl
  exact (St_tensor a b _).2 ((congrArg (tensorObj (TObj a) (TObj b)).st e).mpr
    (tensorObj_tp _ _ (h₁ _ σ₁ hσ₁) (h₂ _ σ₂ hσ₂)))

theorem causC_seqV {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ a}
    {v₂ : Compiled Γ₂ b} (h₁ : CausC K v₁.circ) (h₂ : CausC K v₂.circ) :
    CausC K (Compiled.seqV s v₁ v₂).circ := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  have hout := fun (β β' : Asn (.seq a b)) => outC_par (K := K) (T := .seq a b) s
    (Compiled.seqV s v₁ v₂).circ v₁.circ v₂.circ
    β β' (tsplit a b β).1 (tsplit a b β').1 (tsplit a b β).2 (tsplit a b β').2
    (fun ρ ρ' i i' j j' => wkG_parallel (An := a.ports false) (Bn := b.ports false)
      (Ap := a.ports true) (Bp := b.ports true) s v₁.circ v₂.circ ρ ρ' β.2 β'.2 β.1 β'.1
      i i' j j') σ σ₁ σ₂
  have e : pullDT (A := AF (.seq a b)) (B := (AF a).prod (AF b)) (tjoin a b)
      (outC (Compiled.seqV s v₁ v₂).circ σ (packDT σ₁ σ₂)) =
      tp (outC v₁.circ (CStates.pl s σ) σ₁) (outC v₂.circ (CStates.pr s σ) σ₂) := by
    funext q q'
    refine (hout (tjoin a b q) (tjoin a b q')).trans ?_
    rw [tsplit_tjoin, tsplit_tjoin]
    rfl
  exact (St_seq a b _).2 ((congrArg (seqObj (TObj a) (TObj b)).st e).mpr
    (tp_seqSet (h₁ _ σ₁ hσ₁) fun π hπ => (TObj b).pair (h₂ _ σ₂ hσ₂) hπ))

theorem causC_letUnitV {Γ Γ₁ Γ₂ : Ctx} {c : Ty} (s : Split Γ Γ₁ Γ₂) {v₁ : Compiled Γ₁ .one}
    {v₂ : Compiled Γ₂ c} (h₁ : CausC K v₁.circ) (h₂ : CausC K v₂.circ) :
    CausC K (Compiled.letUnitV s v₁ v₂).circ := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  have hout := fun (β β' : Asn c) => outC_par (K := K) (a := .one) (b := c) s
    (Compiled.letUnitV s v₁ v₂).circ v₁.circ v₂.circ β β' ((), ()) ((), ()) β β'
    (fun ρ ρ' i i' j j' => wkG_parallel (An := []) (Bn := c.ports false)
      (Ap := []) (Bp := c.ports true) s v₁.circ v₂.circ ρ ρ' β.2 β'.2 β.1 β'.1
      i i' j j') σ σ₁ σ₂
  have h1 : outC v₁.circ (CStates.pl s σ) σ₁ ((), ()) ((), ()) = 1 :=
    (pr_dlt_one _).symm.trans (h₁ _ σ₁ hσ₁)
  have e : outC (Compiled.letUnitV s v₁ v₂).circ σ (packDT σ₁ σ₂) =
      outC v₂.circ (CStates.pr s σ) σ₂ := by
    funext β β'
    refine (hout β β').trans ?_
    rw [h1, K_one_mul]
  exact (congrArg (St c) e).mpr (h₂ _ σ₂ hσ₂)

theorem causC_muxV {Γ Γ₀ Δ : Ctx} {a : Ty} (sp : Split Γ Γ₀ Δ) {vc : Compiled Γ₀ Q}
    {v₀ v₁ : Compiled Δ a} (hc : CausC K vc.circ) (h₀ : CausC K v₀.circ)
    (h₁ : CausC K v₁.circ) : CausC K (Compiled.muxV sp vc v₀ v₁).circ :=
  causC_muxCore sp vc.circ _ _ hc
    (causC_padArm _ (Nat.mul_div_cancel' (Nat.dvd_lcm_left _ _)) v₀.circ h₀)
    (causC_recastOut _ _
      (causC_padArm _ (Nat.mul_div_cancel' (Nat.dvd_lcm_right _ _)) v₁.circ h₁))

theorem causC_letPairQ {Γ₂ : Ctx} {A B C : Ty} (vn : Compiled (A :: B :: Γ₂) C)
    (h : CausC K vn.circ) :
    CausC K (Γ := Γ₂) (a := .arr (.tensor A B) C) (Compiled.letPairQ vn) := by
  intro σ σR hR
  refine st_letPair vn.circ h σ σR hR _ fun q q' γ γ' => ?_
  refine (outC_apply _ σ σR _ _).trans (FT.sum_congr _ fun ρ => FT.sum_congr _ fun ρ' => ?_)
  exact congrArg (· * σ.eval ρ ρ') (congrArg (pr σR) (funext fun z => funext fun z' =>
    wk_letPairQ vn ρ ρ' q.1 q'.1 q.2 q'.2 γ γ' z z'))

theorem causC_letSeqQ {Γ₂ Δ Θ : Ctx} {A B C D : Ty} (s' : Split Γ₂ Δ Θ)
    (v₁ : Compiled (A :: Δ) C) (v₂ : Compiled (B :: Θ) D) (h₁ : CausC K v₁.circ)
    (h₂ : CausC K v₂.circ) :
    CausC K (Γ := Γ₂) (a := .arr (.seq A B) (.seq C D)) (Compiled.letSeqQ s' v₁ v₂) := by
  refine causC_of_pack _ fun σ σ₁ σ₂ hσ₁ hσ₂ => ?_
  exact st_letSeq _ _ _ (lam_st v₁.circ h₁ (CStates.pl s' σ) σ₁ hσ₁)
    (lam_st v₂.circ h₂ (CStates.pr s' σ) σ₂ hσ₂)
    (fun pA pA' pB pB' γC γC' γD γD' => outC_parK (T := .arr (.seq A B) (.seq C D)) s'
      (Compiled.letSeqQ s' v₁ v₂) _ _
      (fun ρ ρ' i i' => wk v₁.circ ((pA, ρ), γC) ((pA', ρ'), γC') i i')
      (fun ρ ρ' j j' => wk v₂.circ ((pB, ρ), γD) ((pB', ρ'), γD') j j')
      (fun ρ ρ' i i' j j' => wk_letSeqQ s' v₁ v₂ ρ ρ' pA pA' pB pB' γC γC' γD γD' i i' j j')
      σ σ₁ σ₂)

end

end Caus
end Qif
