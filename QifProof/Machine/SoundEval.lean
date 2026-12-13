import QifProof.Machine.Spec

/-!
# Soundness of the evaluation rule (`docs/operational-semantics.tex` §4.2)

`evalRule_wp`: every reply of `eval t ρ` assembled by `evalRule` meets its specification
`W(T) = Σ_γ W(ρ)(γ) · ⟦t⟧(γ)`, assuming only the specifications of its subcalls (evaluation of
the immediate subterms, binding to the clients of `Client.ker`).  No induction is involved: the
recursion is carried by the machine (`Runs.sound`).

Ingredients: splitting an environment along a context split (`Env.split_spec`, restored by
`SplitR.wrap`: `wrap_W`), exchanging (`Env.exch_spec` and the invariance of context sums under
`Exchange.act`, `csum_act`), sequence introduction (`seqIntro_W`), and reindexing of the
assignment sums of `⊗`, `◁`, `⊸` (`asum_tensor`, `asum_seq`, `asum_arr`).
-/

namespace Qif
open Basis Circ

section
variable {K : Type} [Scalar K] [GateInterp K]

namespace SoundEval

omit [GateInterp K] in
theorem mul_ite_zero (a : K) (p : Prop) [Decidable p] (b : K) :
    a * (if p then b else 0) = if p then a * b else 0 := by
  by_cases hp : p <;> simp [hp]

omit [GateInterp K] in
/-- Sums over a context are invariant under an exchange. -/
theorem csum_act : {Γ Δ : Ctx} → (E : Exchange Γ Δ) → (G : CAsn Γ → K) →
    csum Δ (fun γ => G (E.act γ)) = csum Γ G
  | _, _, .refl, _ => rfl
  | _, _, .swap, G => by
    simp only [csum, Exchange.act_swap]
    exact asum_comm _ _ _
  | _, _, .keep E, G => by
    simp only [csum, Exchange.act_keep]
    exact asum_congr fun x => csum_act E (fun ρ => G (x, ρ))
  | _, _, .comp E₁ E₂, G => by
    simp only [Exchange.act_comp]
    rw [csum_act E₂ (fun γ => G (E₁.act γ)), csum_act E₁ G]

omit [GateInterp K] in
theorem asum_tensor (A B : Ty) (F : Asn (.tensor A B) → K) :
    asum (.tensor A B) F = asum A (fun a => asum B (fun b => F (Asn.mk2 a b))) := by
  simp only [asum, Ty.ports, bsum_append]
  exact bsum_congr fun _ => bsum_comm _ _ _

omit [GateInterp K] in
theorem asum_seq (A B : Ty) (F : Asn (.seq A B) → K) :
    asum (.seq A B) F = asum A (fun a => asum B (fun b => F (Asn.mk2 a b))) := by
  simp only [asum, Ty.ports, bsum_append]
  exact bsum_congr fun _ => bsum_comm _ _ _

omit [GateInterp K] in
theorem asum_arr (A B : Ty) (F : Asn (.arr A B) → K) :
    asum (.arr A B) F = asum A (fun a => asum B (fun b => F (Asn.arrMk a b))) := by
  simp only [asum, Ty.ports, bsum_append]
  rw [bsum_comm (A.ports true) (A.ports false)]
  exact bsum_congr fun _ => bsum_comm _ _ _

omit [GateInterp K] in
theorem asum_one (F : Asn .one → K) : asum .one F = F ((), ()) := by
  simp [asum, Ty.ports]

omit [GateInterp K] in
/-- Product of two context sums. -/
theorem csum_mul_csum (Γ₁ Γ₂ : Ctx) (P : CAsn Γ₁ → K) (Q : CAsn Γ₂ → K) :
    csum Γ₁ P * csum Γ₂ Q = csum Γ₁ (fun γ₁ => csum Γ₂ (fun γ₂ => P γ₁ * Q γ₂)) := by
  rw [csum_mul_right]
  exact csum_congr fun γ₁ => csum_mul_left _ _ _

omit [GateInterp K] in
theorem sum_prod_asum (A : Ty) (Γ₁ Γ₂ : Ctx) (a : CAsn Γ₁ → K) (b : CAsn Γ₂ → K)
    (c : CAsn Γ₁ → Asn A → K) (d : CAsn Γ₂ → Asn A → K) :
    asum A (fun α => csum Γ₁ (fun γ₁ => a γ₁ * c γ₁ α) * csum Γ₂ (fun γ₂ => b γ₂ * d γ₂ α)) =
      csum Γ₁ (fun γ₁ => csum Γ₂ (fun γ₂ => a γ₁ * b γ₂ * asum A (fun α => c γ₁ α * d γ₂ α))) := by
  rw [asum_congr fun α => csum_mul_csum Γ₁ Γ₂ _ _, ← csum_asum_comm]
  refine csum_congr fun γ₁ => ?_
  rw [← csum_asum_comm]
  refine csum_congr fun γ₂ => ?_
  rw [asum_mul_left]
  exact asum_congr fun α => by grind

omit [GateInterp K] in
theorem sum_prod3 (A : Ty) (Γ₁ Δ Θ : Ctx) (a : CAsn Γ₁ → K) (b : CAsn Δ → K) (c : CAsn Θ → K)
    (m : CAsn Γ₁ → Asn A → K) (p : CAsn Δ → Asn A → K) (q : CAsn Θ → Asn A → K) :
    asum A (fun α => csum Γ₁ (fun γ₁ => a γ₁ * m γ₁ α) *
      (csum Δ (fun δ => b δ * p δ α) * csum Θ (fun θ => c θ * q θ α))) =
    csum Γ₁ (fun γ₁ => csum Δ (fun δ => csum Θ (fun θ =>
      a γ₁ * (b δ * c θ) * asum A (fun α => m γ₁ α * (p δ α * q θ α))))) := by
  have e : ∀ α, csum Γ₁ (fun γ₁ => a γ₁ * m γ₁ α) *
      (csum Δ (fun δ => b δ * p δ α) * csum Θ (fun θ => c θ * q θ α)) =
      csum Γ₁ (fun γ₁ => csum Δ (fun δ => csum Θ (fun θ =>
        a γ₁ * m γ₁ α * (b δ * p δ α * (c θ * q θ α))))) := by
    intro α
    rw [csum_mul_csum Δ Θ, csum_mul_csum Γ₁ Δ]
    exact csum_congr fun γ₁ => csum_congr fun δ => csum_mul_left _ _ _
  rw [asum_congr e, ← csum_asum_comm]
  refine csum_congr fun γ₁ => ?_
  rw [← csum_asum_comm]
  refine csum_congr fun δ => ?_
  rw [← csum_asum_comm]
  refine csum_congr fun θ => ?_
  rw [asum_mul_left]
  exact asum_congr fun α => by grind

omit [GateInterp K] in
/-- The control wire of a choice. -/
theorem asum_Q_ite (b : Basis (Q.ports true)) (G : Asn Q → K) :
    asum Q (fun q => if q.1 = b then G q else 0) = G (b, ()) := by
  show bsum (Q.ports true) (fun p => bsum [] (fun n => if p = b then G (p, n) else 0)) = G (b, ())
  simp only [bsum_nil]
  exact bsum_ite_eq _ b (fun p => G (p, ()))

theorem bits_Q (b : Basis (Q.ports true)) : (bits b = [true]) ↔ ¬ (b.1 = 0) := by
  obtain ⟨i, u⟩ := b
  have hu : bits u = [] := bits_nil_of u rfl
  show ((i.val == 1) :: bits u = [true]) ↔ ¬ i = 0
  rw [hu]
  rcases fin2_cases i with rfl | rfl <;> simp

/-- Evaluating under a split environment: the restoring permutations and the split
witness turn a factorised witness into the contraction over the whole context. -/
theorem wrap_W {Γ Γ₁ Γ₂ : Ctx} {n e : Nat} (s : Split Γ Γ₁ Γ₂) (ρ : Env Γ n e) {B : Ty}
    (T : Plan B ((Env.split s ρ).n₁ + (Env.split s ρ).n₂)
      ((Env.split s ρ).e₁ + (Env.split s ρ).e₂))
    (β : Asn B) (F : CAsn Γ₁ → CAsn Γ₂ → K)
    (hT : ∀ j₁ j₂ k₁ k₂ : List Bool, j₁.length = (Env.split s ρ).n₁ →
      j₂.length = (Env.split s ρ).n₂ → k₁.length = (Env.split s ρ).e₁ →
      k₂.length = (Env.split s ρ).e₂ →
      T.W (j₁ ++ j₂) β (k₁ ++ k₂) = csum Γ₁ (fun γ₁ => csum Γ₂ (fun γ₂ =>
        (Env.split s ρ).ρ₁.W j₁ γ₁ k₁ * (Env.split s ρ).ρ₂.W j₂ γ₂ k₂ * F γ₁ γ₂)))
    {i o : List Bool} (hi : i.length = n) (ho : o.length = e) :
    ((Env.split s ρ).wrap T).W i β o = csum Γ (fun γ => ρ.W i γ o * F (s.pl γ) (s.pr γ)) := by
  obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.split_spec (K := K) s ρ
  have hx := (Env.split s ρ).hn
  have hy := (Env.split s ρ).he
  have hf : (fi i).length = n := hpi.len_f i hi
  have hg : (go o).length = e := hpo.len_g o ho
  show (Plan.pre _ (Plan.post (T.cast _ _) _)).W i β o = _
  rw [Plan.W_pre hpi _ hi, Plan.W_post hpo _ _ _ ho, Plan.W_cast,
    ← List.take_append_drop (Env.split s ρ).n₁ (fi i),
    ← List.take_append_drop (Env.split s ρ).e₁ (go o),
    hT _ _ _ _ (len_take hf (by omega)) (len_drop hf hx) (len_take hg (by omega))
      (len_drop hg hy), csum_split s]
  refine csum_congr (fun γ₁ => csum_congr (fun γ₂ => ?_))
  rw [H i o γ₁ γ₂ hi ho, Split.pl_join, Split.pr_join]

end SoundEval

open SoundEval

theorem evalRule_wp {Γ : Ctx} {A : Ty} {n e : Nat} (t : Term .q Γ A) (h : t.injFree = true)
    (ρ : Env Γ n e) : (evalRule t h ρ).WP (K := K) (Cmd.Spec (K := K) (.eval t h ρ)) := by
  match t, h, ρ with
  | .var _ _, _, .cons (n₁ := n₁) (e₁ := e₁) v .nil hn he =>
    show Cmd.Spec _ _
    intro i o β hi ho
    have hi' : i.length = n₁ := by omega
    have ho' : o.length = e₁ := by omega
    rw [Plan.W_cast, Plan.W_ret]
    simp only [csum, sem, Env.W, List.take_of_length_le (Nat.le_of_eq hi'),
      List.take_of_length_le (Nat.le_of_eq ho'), List.drop_of_length_le (Nat.le_of_eq hi'),
      List.drop_of_length_le (Nat.le_of_eq ho')]
    simp
  | .unit, _, .nil =>
    show Cmd.Spec _ _
    intro i o β hi ho
    simp [Plan.W_ret, Val.W, Env.W, csum, sem]
  | .exch E t, h, ρ =>
    intro (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.exch_spec (K := K) E ρ
    rw [Plan.W_pre hpi _ hi, Plan.W_post hpo _ _ _ ho,
      hT _ _ β (hpi.len_f i hi) (hpo.len_g o ho)]
    rw [← csum_act E (fun γ => (Env.exch E ρ).ρ.W (fi i) γ (go o) * sem t γ β)]
    exact csum_congr fun γ => by rw [H i o γ hi ho]; rfl
  | .lam t, h, ρ =>
    show Cmd.Spec _ _
    intro i o β hi ho
    rfl
  | .app s f a, h, ρ =>
    intro Tf hTf Ta hTa (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ T β (fun γ₁ γ₂ => asum _ (fun α => sem f γ₁ (Asn.arrMk α β) * sem a γ₂ α))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [hT j₁ j₂ k₁ k₂ β h₁ h₂ h₃ h₄, asum_arr]
    simp only [Client.ker, Asn.res, Asn.arg, Asn.arrMk, split_append, Prod.eta, mul_ite_zero,
      asum_ite_eq]
    have e1 := fun φ => hTf j₁ k₁ φ h₁ h₃
    have e2 := fun α => hTa j₂ k₂ α h₂ h₄
    simp only [e1, e2]
    exact sum_prod_asum _ _ _ _ _ _ _
  | .pair s t u, h, ρ =>
    intro Tt hTt Tu hTu (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ T β (fun γ₁ γ₂ => sem t γ₁ (Asn.fst β) * sem u γ₂ (Asn.snd β))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [hT j₁ j₂ k₁ k₂ β h₁ h₂ h₃ h₄]
    simp only [Client.ker, mul_ite_zero, asum_ite_eq']
    rw [hTt j₁ k₁ _ h₁ h₃, hTu j₂ k₂ _ h₂ h₄, csum_mul_csum]
    exact csum_congr fun γ₁ => csum_congr fun γ₂ => by grind
  | .letUnit s t u, h, ρ =>
    intro Tt hTt (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ T β (fun γ₁ γ₂ => sem t γ₁ ((), ()) * sem u γ₂ β)
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [hT j₁ j₂ k₁ k₂ β h₁ h₂ h₃ h₄, asum_one]
    simp only [Client.ker]
    rw [hTt j₁ k₁ _ h₁ h₃, csum_mul_csum]
    exact csum_congr fun γ₁ => csum_congr fun γ₂ => by grind
  | .letPair s M N, h, ρ =>
    intro TM hTM (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ T β (fun γ₁ γ₂ => asum (.tensor _ _) (fun α => sem M γ₁ α *
        sem N (Asn.fst α, (Asn.snd α, γ₂)) β))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [hT j₁ j₂ k₁ k₂ β h₁ h₂ h₃ h₄]
    simp only [Client.ker]
    have e1 := fun α => hTM j₁ k₁ α h₁ h₃
    simp only [e1]
    exact sum_prod_asum _ _ _ _ _ _ _
  | .gate g, _, .nil =>
    show Cmd.Spec _ _
    intro i o β hi ho
    simp only [Plan.W_ret, Val.W, Env.W, csum]
    split <;> simp
  | .inj .., h, _ => exact absurd h (by simp [Term.injFree])
  | .cast a b hn ha hb, _, .nil =>
    show Cmd.Spec _ _
    intro i o β hi ho
    simp only [Plan.W_ret, Val.W, Env.W, csum]
    split <;> simp
  | .seq s t u, h, ρ =>
    intro (T : Plan _ _ _) hT (U : Plan _ _ _) hU
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ _ β (fun γ₁ γ₂ => sem t γ₁ (Asn.fst β) * sem u γ₂ (Asn.snd β))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [Plan.W_ret, seqIntro_W _ _ (by simp; omega) (by simp; omega), List.take_left' h₁,
      List.drop_left' h₁, List.take_left' h₃, List.drop_left' h₃, hT j₁ k₁ _ h₁ h₃,
      hU j₂ k₂ _ h₂ h₄, csum_mul_csum]
    exact csum_congr fun γ₁ => csum_congr fun γ₂ => by grind
  | .letSeq s s' M N₁ N₂, h, ρ =>
    intro TM hTM (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ _ β (fun γ₁ γ₂ => asum (.seq _ _) (fun α => sem M γ₁ α *
        (sem N₁ (Asn.fst α, s'.pl γ₂) (Asn.fst β) * sem N₂ (Asn.snd α, s'.pr γ₂) (Asn.snd β))))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.split_spec (K := K) s' (Env.split s ρ).ρ₂
    have hyn := (Env.split s' (Env.split s ρ).ρ₂).hn
    have hye := (Env.split s' (Env.split s ρ).ρ₂).he
    have hf : (fi j₂).length = (Env.split s ρ).n₂ := hpi.len_f _ h₂
    have hg : (go k₂).length = (Env.split s ρ).e₂ := hpo.len_g _ h₄
    rw [Plan.W_pre (IsPerm.par rfl (IsPerm.id _) hpi) _ (by simp; omega),
      Plan.W_post (IsPerm.par rfl (IsPerm.id _) hpo) _ _ _ (by simp; omega), Plan.W_cast]
    simp only [List.take_left' h₁, List.drop_left' h₁, List.take_left' h₃, List.drop_left' h₃]
    rw [hT j₁ (fi j₂) k₁ (go k₂) β h₁ (by omega) h₃ (by omega)]
    simp only [Client.ker, Val.W, sem, split_append]
    have e1 := fun α => hTM j₁ k₁ α h₁ h₃
    simp only [e1]
    rw [sum_prod3]
    refine csum_congr fun γ₁ => ?_
    rw [csum_split s']
    refine csum_congr fun δ => csum_congr fun θ => ?_
    rw [H j₂ k₂ δ θ h₂ h₄, Split.pl_join, Split.pr_join]
  | .awaitQ hA t, h, ρ =>
    intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT'
    show Cmd.Spec _ _
    intro i o β hi ho
    have e := hT' i [] o [] β hi rfl ho rfl
    rw [List.append_nil, List.append_nil] at e
    rw [e]
    simp only [Client.ker, mul_ite_zero, Lean.Grind.Semiring.mul_one, asum_ite_eq]
    exact hT i o _ hi ho
  | .expose hF t, h, ρ =>
    intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT'
    show Cmd.Spec _ _
    intro i o β hi ho
    have e := hT' i [] o [] β hi rfl ho rfl
    rw [List.append_nil, List.append_nil] at e
    rw [e]
    simp only [Client.ker, mul_ite_zero, Lean.Grind.Semiring.mul_one, asum_ite_eq]
    exact hT i o _ hi ho
  | .assocL t, h, ρ =>
    intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT'
    show Cmd.Spec _ _
    intro i o β hi ho
    have e := hT' i [] o [] β hi rfl ho rfl
    rw [List.append_nil, List.append_nil] at e
    rw [e]
    simp only [Client.ker, mul_ite_zero, Lean.Grind.Semiring.mul_one, asum_ite_eq]
    exact hT i o _ hi ho
  | .assocR t, h, ρ =>
    intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT'
    show Cmd.Spec _ _
    intro i o β hi ho
    have e := hT' i [] o [] β hi rfl ho rfl
    rw [List.append_nil, List.append_nil] at e
    rw [e]
    simp only [Client.ker, mul_ite_zero, Lean.Grind.Semiring.mul_one, asum_ite_eq]
    exact hT i o _ hi ho
  | .interch t, h, ρ =>
    intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT'
    show Cmd.Spec _ _
    intro i o β hi ho
    have e := hT' i [] o [] β hi rfl ho rfl
    rw [List.append_nil, List.append_nil] at e
    rw [e]
    simp only [Client.ker, mul_ite_zero, Lean.Grind.Semiring.mul_one, asum_ite_eq]
    exact hT i o _ hi ho
  | .mux s c t₀ t₁, h, ρ =>
    intro Tc hTc T₀ hT₀ T₁ hT₁ (T : Plan _ _ _) hT
    show Cmd.Spec _ _
    intro i o β hi ho
    refine wrap_W s ρ T β (fun γ₁ γ₂ => sem c γ₁ ((split β.1).2, ()) *
        (if (split β.1).2.1 = 0 then sem t₀ γ₂ (Asn.fst β) else sem t₁ γ₂ (Asn.fst β)))
      (fun j₁ j₂ k₁ k₂ h₁ h₂ h₃ h₄ => ?_) hi ho
    rw [hT j₁ j₂ k₁ k₂ β h₁ h₂ h₃ h₄]
    simp only [Client.ker, mul_ite_zero]
    rw [asum_Q_ite, hTc j₁ k₁ _ h₁ h₃]
    by_cases hb : (split β.1).2.1 = 0
    · have hb' : ¬ (bits (split β.1).2 = [true]) := fun e => (bits_Q _).1 e hb
      simp only [hb, hb', ite_true, ite_false]
      rw [hT₀ j₂ k₂ _ h₂ h₄, csum_mul_csum]
      exact csum_congr fun γ₁ => csum_congr fun γ₂ => by grind
    · have hb' : bits (split β.1).2 = [true] := (bits_Q _).2 hb
      simp only [hb, hb', ite_true, ite_false]
      rw [hT₁ j₂ k₂ _ h₂ h₄, csum_mul_csum]
      exact csum_congr fun γ₁ => csum_congr fun γ₂ => by grind

end

end Qif
