import Qif.Machine.CEK
import QifProof.Machine.Root

/-!
# Correctness of the first-order (`Type 0`) CEK machine

Proves that the defunctionalized first-order CEK machine (`Qif.Machine.CEK`) is
deterministic, satisfies unconditional progress, agrees step-for-step with the
executable transition function `CEKState.step`, and terminates with the exact same
normal circuit as `compileQ` and `denoteQ`.
-/

namespace Qif

namespace CEKState

/-- Reflexive-transitive closure of `CEKStep`. -/
inductive CEKStar {w : Nat} : CEKState w → CEKState w → Prop where
  | refl (s : CEKState w) : CEKStar s s
  | step {s₁ s₂ s₃ : CEKState w} : CEKStep s₁ s₂ → CEKStar s₂ s₃ → CEKStar s₁ s₃

theorem CEKStar.trans {w : Nat} {s₁ s₂ s₃ : CEKState w}
    (h₁ : CEKStar s₁ s₂) (h₂ : CEKStar s₂ s₃) : CEKStar s₁ s₃ := by
  induction h₁ with
  | refl _ => exact h₂
  | step hs _ ih => exact .step hs (ih h₂)

private theorem stepFrame_sound {α β : AnsKind} {w : Nat} (v : AnsVal α) (f : CEKFrame α β)
    (K : CEKStack β w) : CEKStep (.ret v (.cons f K)) (stepFrame v f K) := by
  cases f with
  | rootRead hk => exact .retRootRead hk v K
  | exchWrap x => exact .retExchWrap x v K
  | wrapPlan x => exact .retWrapPlan x v K
  | appEvalArg x a ha => exact .retAppEvalArg x a ha v K
  | appBind x Tf => exact .retAppBind x Tf v K
  | pairEvalR x u hu => exact .retPairEvalR x u hu v K
  | pairBind x Tt => exact .retPairBind x Tt v K
  | letUnitBind x u hu => exact .retLetUnitBind x u hu v K
  | letPairBind x N hN => exact .retLetPairBind x N hN v K
  | seqEvalR x u hu => exact .retSeqEvalR x u hu v K
  | seqRet x T => exact .retSeqRet x T v K
  | letSeqBind x y N₁ h₁ N₂ h₂ => exact .retLetSeqBind x y N₁ h₁ N₂ h₂ v K
  | letSeqWrap x y => exact .retLetSeqWrap x y v K
  | awaitBind hA => exact .retAwaitBind hA v K
  | exposeBind hF => exact .retExposeBind hF v K
  | assocLBind => exact .retAssocLBind v K
  | assocRBind => exact .retAssocRBind v K
  | interchBind => exact .retInterchBind v K
  | muxEvalT0 x t₀ h₀ t₁ h₁ => exact .retMuxEvalT0 x t₀ h₀ t₁ h₁ v K
  | muxEvalT1 x Tc t₁ h₁ => exact .retMuxEvalT1 x Tc t₁ h₁ v K
  | muxBind x Tc T₀ => exact .retMuxBind x Tc T₀ v K
  | apGate g u => exact .retApGate g u v K
  | apCast a b hn ha hb u => exact .retApCast a b hn ha hb u v K
  | apExposedSplit hF f he u => exact .retApExposedSplit hF f he u v K
  | apExposedSplitDone hF f he u => exact .retApExposedSplitDone hF f he u v K
  | apExposedRead hF f he u L => exact .retApExposedRead hF f he u L v K
  | apFormal A B u => exact .retApFormal A B u v K
  | bindPre P => exact .retBindPre P v K
  | bindPost P => exact .retBindPost P v K
  | bindKeep k hn he => exact .retBindKeep k hn he v K
  | bindCaseL T₁ κ hn he => exact .retBindCaseL T₁ κ hn he v K
  | bindCaseR T₀' hn he => exact .retBindCaseR T₀' v hn he K
  | swapIOFrame => exact .retSwapIO v K
  | castPlanFrame hn he => exact .retCastPlan hn he v K
  | letSeqInvokeR R η => exact .retLetSeqInvokeR R η v K
  | letSeqInvokeRet TL => exact .retLetSeqInvokeRet TL v K
  | awaitBindPair hA L R => exact .retAwaitBindPair hA L R v K
  | awaitPlanFrame hA L D => exact .retAwaitPlan hA L D v K
  | assocLSplit T => exact .retAssocLSplit T v K
  | assocRSplit L => exact .retAssocRSplit L v K
  | interchBindR R M N hn he => exact .retInterchBindR R M N hn he v K
  | interchRet LM hn he => exact .retInterchRet LM hn he v K
  | splitPre P => exact .retSplitPre P v K
  | splitPost P => exact .retSplitPost P v K
  | splitKeep k hn he => exact .retSplitKeep k hn he v K
  | splitCaseL T₁ hn he => exact .retSplitCaseL T₁ hn he v K
  | splitCaseR L₀ R₀ hn he => exact .retSplitCaseR L₀ R₀ hn he v K
  | readPairR v₁ v₂ hn => exact .retReadPairR v₁ v₂ hn v K
  | readPairWrap v₁ v₂ hn D₁ => exact .retReadPairWrap v₁ v₂ hn D₁ v K
  | readSeqR L R => exact .retReadSeqR L R v K
  | readSeqWrap L DL => exact .retReadSeqWrap L DL v K
  | readArrowRead f => exact .retReadArrowRead f v K
  | readArrowWrap f => exact .retReadArrowWrap f v K
  | readPre P => exact .retReadPre P v K
  | readPost P hT => exact .retReadPost P hT v K
  | readKeep k hn => exact .retReadKeep k hn v K
  | readCaseR T₁ hn => exact .retReadCaseR T₁ hn v K
  | readCaseWrap D₀ hn => exact .retReadCaseWrap D₀ hn v K

private theorem stepCmd_sound {w : Nat} (c : Cmd) (K : CEKStack c.kind w) :
    CEKStep (.cmd c K) (stepCmd c K) := by
  cases c with
  | eval t h ρ =>
    cases t with
    | var a ha =>
      cases ρ with
      | cons v ρ' hn he =>
        cases ρ' with
        | nil => exact .evalVar v hn he K
    | unit =>
      cases ρ with
      | nil => exact .evalUnit K
    | exch E t => exact .evalExch E t h ρ K
    | lam t => exact .evalLam t h ρ K
    | app s f a => exact .evalApp s f a h ρ K
    | pair s t u => exact .evalPair s t u h ρ K
    | letUnit s t u => exact .evalLetUnit s t u h ρ K
    | letPair s M N => exact .evalLetPair s M N h ρ K
    | gate g =>
      cases ρ with
      | nil => exact .evalGate g h K
    | inj _ _ _ => simp [Term.injFree] at h
    | cast a b hn ha hb =>
      cases ρ with
      | nil => exact .evalCast a b hn ha hb h K
    | seq s t u => exact .evalSeq s t u h ρ K
    | letSeq s s' M N₁ N₂ => exact .evalLetSeq s s' M N₁ N₂ h ρ K
    | awaitQ hA t => exact .evalAwaitQ hA t h ρ K
    | expose hF t => exact .evalExpose hF t h ρ K
    | assocL t => exact .evalAssocL t h ρ K
    | assocR t => exact .evalAssocR t h ρ K
    | interch t => exact .evalInterch t h ρ K
    | mux s c t₀ t₁ => exact .evalMux s c t₀ t₁ h ρ K
  | ap f v =>
    cases f with
    | lam t h ρ => exact .apLam t h ρ v K
    | prim g => exact .apPrim g v K
    | castv _ _ hn ha hb => exact .apCastv _ _ hn ha hb v K
    | exposed hF f he => exact .apExposed hF f he v K
    | formal _ _ => exact .apFormal _ _ v K
  | bind T κ =>
    cases T with
    | ret v => exact .bindRet v κ K
    | pre P T => exact .bindPre P T κ K
    | post T P => exact .bindPost T P κ K
    | keep k T hn he => exact .bindKeep k T hn he κ K
    | case T₀ T₁ hn he => exact .bindCase T₀ T₁ hn he κ K
  | invoke κ v =>
    cases κ with
    | appArg g => exact .invokeAppArg g v K
    | appFun Tx => exact .invokeAppFun Tx v K
    | pairL U => exact .invokePairL U v K
    | pairR v₁ => exact .invokePairR v₁ v K
    | letUnit N hN ρ =>
      cases v with
      | unit => exact .invokeLetUnit N hN ρ K
    | letPair N hN ρ =>
      cases v with
      | pair v₁ v₂ hn he => exact .invokeLetPair N hN ρ v₁ v₂ hn he K
    | letSeq κ η =>
      cases v with
      | seqv L R => exact .invokeLetSeq κ η L R K
    | await hA =>
      cases v with
      | seqv L R => exact .invokeAwait hA L R K
    | expose hF => exact .invokeExpose hF v K
    | assocL =>
      cases v with
      | seqv P T => exact .invokeAssocL P T K
    | assocR =>
      cases v with
      | seqv L P => exact .invokeAssocR L P K
    | interch =>
      cases v with
      | pair v₁ v₂ hn he =>
        cases v₁ with
        | seqv L R =>
          cases v₂ with
          | seqv M N => exact .invokeInterch L R M N hn he K
    | mux T₀ T₁ =>
      cases v with
      | wire k => exact .invokeMux T₀ T₁ K
  | split T =>
    cases T with
    | ret v =>
      cases v with
      | seqv L R => exact .splitRet L R K
    | pre P T => exact .splitPre P T K
    | post T P => exact .splitPost T P K
    | keep k T hn he => exact .splitKeep k T hn he K
    | case T₀ T₁ hn he => exact .splitCase T₀ T₁ hn he K
  | read T =>
    cases T with
    | ret v =>
      cases v with
      | unit => exact .readUnit K
      | bitw => exact .readBitw K
      | wire _ => exact .readWire _ K
      | pair v₁ v₂ hn he => exact .readPair v₁ v₂ hn he K
      | seqv L R => exact .readSeqv L R K
      | lam t h ρ => exact .readLam t h ρ K
      | prim g => exact .readPrim g K
      | castv a b hn ha hb => exact .readCastv a b hn ha hb K
      | exposed hF f he => exact .readExposed hF f he K
      | formal A B => exact .readFormal A B K
    | pre P T => exact .readPre P T K
    | post T P => exact .readPost T P K
    | keep k T hn he => exact .readKeep k T hn he K
    | case T₀ T₁ hn he => exact .readCase T₀ T₁ hn he K

/-- Exact correspondence between the executable step function and the inductive relation. -/
theorem step_eq_some_iff {w : Nat} (s s' : CEKState w) :
    s.step = some s' ↔ CEKStep s s' := by
  constructor
  · intro h
    cases s with
    | ret v K =>
      cases K with
      | nil => simp [step] at h
      | cons f K =>
        simp only [step, Option.some.injEq] at h
        subst h
        exact stepFrame_sound v f K
    | cmd c K =>
      simp only [step, Option.some.injEq] at h
      subst h
      exact stepCmd_sound c K
  · intro h
    cases h <;> rfl

/-- **Determinism**: every CEK state has at most one successor under `CEKStep`. -/
theorem cekStep_deterministic {w : Nat} {s s₁ s₂ : CEKState w}
    (h₁ : CEKStep s s₁) (h₂ : CEKStep s s₂) : s₁ = s₂ := by
  rw [← step_eq_some_iff] at h₁ h₂
  rw [h₁] at h₂
  exact Option.some.inj h₂

/-- **Progress**: every CEK state is either final or takes a unique small step. -/
theorem cek_progress {w : Nat} (s : CEKState w) :
    s.isFinal ∨ ∃ s', CEKStep s s' ∧ ∀ s'', CEKStep s s'' → s'' = s' := by
  cases h : s.step with
  | none =>
    left
    cases s with
    | ret v K =>
      cases K with
      | nil => trivial
      | cons f K => simp [step] at h
    | cmd c K => simp [step] at h
  | some s' =>
    right
    refine ⟨s', (step_eq_some_iff s s').mp h, fun s'' hs'' => ?_⟩
    exact cekStep_deterministic hs'' ((step_eq_some_iff s s').mp h)

theorem runFuel_final {w : Nat} {s : CEKState w} (h : s.step = none) :
    ∀ n, runFuel n s = s
  | 0 => rfl
  | n + 1 => by simp [runFuel, h]

theorem runFuel_add {w : Nat} : (n m : Nat) → (s : CEKState w) →
    runFuel (n + m) s = runFuel m (runFuel n s)
  | 0, m, s => by simp [runFuel]
  | n + 1, m, s => by
    rw [Nat.add_right_comm]
    simp only [runFuel]
    cases h : s.step with
    | none => simp [runFuel_final h]
    | some s' => exact runFuel_add n m s'

theorem runFuel_of_cekStar {w : Nat} {s s' : CEKState w} (h : CEKStar s s') :
    ∃ n, runFuel n s = s' := by
  induction h with
  | refl s => exact ⟨0, rfl⟩
  | @step a b c hs _ ih =>
    obtain ⟨n, hn⟩ := ih
    refine ⟨1 + n, ?_⟩
    rw [runFuel_add]
    have h1 : runFuel 1 a = b := by
      simp only [runFuel, (step_eq_some_iff a b).mpr hs]
    rw [h1, hn]

theorem runFuel_eq_of_cekStar_final {w : Nat} {s : CEKState w} {D : Circ w}
    (h : CEKStar s (.ret D .nil)) :
    ∃ N, ∀ fuel, N ≤ fuel → (runFuel fuel s).result = some D := by
  obtain ⟨N, hN⟩ := runFuel_of_cekStar h
  refine ⟨N, fun fuel hf => ?_⟩
  rw [show fuel = N + (fuel - N) by omega, runFuel_add, hN, runFuel_final rfl]
  rfl

end CEKState

/-! ## Simulation between `Runs` and `CEKStep` -/

/-- Bounded-depth big-step runs, enabling strong induction over `Cmd.rule`. -/
private inductive RunsN : Nat → {α : Type} → Prog α → α → Prop where
  | ret {n : Nat} {α : Type} (a : α) : RunsN (n + 1) (.ret a) a
  | call {n₁ n₂ : Nat} {α : Type} (c : Cmd) (k : c.Reply → Prog α) (r : c.Reply) (a : α) :
      RunsN n₁ c.rule r → RunsN n₂ (k r) a → RunsN (n₁ + n₂ + 1) (.call c k) a

private theorem runs_to_runsN {α : Type} {p : Prog α} {a : α} (h : Runs p a) :
    ∃ n, RunsN n p a := by
  induction h with
  | ret a => exact ⟨1, .ret a⟩
  | call c k r a _ _ ih₁ ih₂ =>
    obtain ⟨n₁, hn₁⟩ := ih₁
    obtain ⟨n₂, hn₂⟩ := ih₂
    exact ⟨n₁ + n₂ + 1, .call c k r a hn₁ hn₂⟩

private theorem runsN_ret_inv {n : Nat} {α : Type} {a b : α} (h : RunsN n (.ret a) b) :
    b = a := by
  cases h; rfl

private theorem runsN_call_inv {n : Nat} {α : Type} {c : Cmd} {k : c.Reply → Prog α} {a : α}
    (h : RunsN n (.call c k) a) :
    ∃ n₁ n₂ r, n₁ < n ∧ n₂ < n ∧ RunsN n₁ c.rule r ∧ RunsN n₂ (k r) a := by
  cases h with
  | call _ _ r _ h₁ h₂ =>
    exact ⟨_, _, r, by omega, by omega, h₁, h₂⟩

open CEKState in
private theorem cmd_runsN_to_cek :
    ∀ (n : Nat) (c : Cmd) (r : c.Reply), RunsN n c.rule r →
      ∀ {w : Nat} (K : CEKStack c.kind w), CEKStar (.cmd c K) (.ret (c.toAns r) K) := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro c r hr w K
    cases c with
    | eval t h ρ =>
      cases t with
      | var a ha =>
        cases ρ with
        | cons v ρ' hn he =>
          cases ρ' with
          | nil =>
            have hret := runsN_ret_inv hr
            subst hret
            exact .step (.evalVar v hn he K) (.refl _)
      | unit =>
        cases ρ with
        | nil =>
          have hret := runsN_ret_inv hr
          subst hret
          exact .step (.evalUnit K) (.refl _)
      | exch E t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        subst hret
        exact .step (.evalExch E t h ρ K)
          ((ih n₁ hn₁ _ T h₁ _).trans (.step (.retExchWrap _ T K) (.refl _)))
      | lam t =>
        have hret := runsN_ret_inv hr
        subst hret
        exact .step (.evalLam t h ρ K) (.refl _)
      | app s f a =>
        obtain ⟨n₁, n₂, Tf, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, Ta, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        obtain ⟨n₅, n₆, T, hn₅, _, h₅, h₆⟩ := runsN_call_inv h₄
        have hret := runsN_ret_inv h₆
        subst hret
        have s₁ := ih n₁ hn₁ _ Tf h₁ (.cons (.appEvalArg _ a (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ Ta h₃ (.cons (.appBind _ Tf) K)
        have s₃ := ih n₅ (by omega) _ T h₅ (.cons (.wrapPlan _) K)
        exact .step (.evalApp s f a h ρ K)
          (s₁.trans (.step (.retAppEvalArg _ a _ Tf K)
            (s₂.trans (.step (.retAppBind _ Tf Ta K)
              (s₃.trans (.step (.retWrapPlan _ T K) (.refl _)))))))
      | pair s t u =>
        obtain ⟨n₁, n₂, Tt, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, Tu, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        obtain ⟨n₅, n₆, T, hn₅, _, h₅, h₆⟩ := runsN_call_inv h₄
        have hret := runsN_ret_inv h₆
        subst hret
        have s₁ := ih n₁ hn₁ _ Tt h₁ (.cons (.pairEvalR _ u (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ Tu h₃ (.cons (.pairBind _ Tt) K)
        have s₃ := ih n₅ (by omega) _ T h₅ (.cons (.wrapPlan _) K)
        exact .step (.evalPair s t u h ρ K)
          (s₁.trans (.step (.retPairEvalR _ u _ Tt K)
            (s₂.trans (.step (.retPairBind _ Tt Tu K)
              (s₃.trans (.step (.retWrapPlan _ T K) (.refl _)))))))
      | letUnit s t u =>
        obtain ⟨n₁, n₂, Tt, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        subst hret
        have s₁ := ih n₁ hn₁ _ Tt h₁ (.cons (.letUnitBind _ u (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ T h₃ (.cons (.wrapPlan _) K)
        exact .step (.evalLetUnit s t u h ρ K)
          (s₁.trans (.step (.retLetUnitBind _ u _ Tt K)
            (s₂.trans (.step (.retWrapPlan _ T K) (.refl _)))))
      | letPair s M N =>
        obtain ⟨n₁, n₂, TM, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        subst hret
        have s₁ := ih n₁ hn₁ _ TM h₁ (.cons (.letPairBind _ N (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ T h₃ (.cons (.wrapPlan _) K)
        exact .step (.evalLetPair s M N h ρ K)
          (s₁.trans (.step (.retLetPairBind _ N _ TM K)
            (s₂.trans (.step (.retWrapPlan _ T K) (.refl _)))))
      | gate g =>
        cases ρ with
        | nil =>
          have hret := runsN_ret_inv hr
          subst hret
          exact .step (.evalGate g h K) (.refl _)
      | inj _ _ _ => simp [Term.injFree] at h
      | cast a b hn ha hb =>
        cases ρ with
        | nil =>
          have hret := runsN_ret_inv hr
          subst hret
          exact .step (.evalCast a b hn ha hb h K) (.refl _)
      | seq s t u =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, U, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        subst hret
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons (.seqEvalR _ u (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ U h₃ (.cons (.seqRet _ T) K)
        exact .step (.evalSeq s t u h ρ K)
          (s₁.trans (.step (.retSeqEvalR _ u _ T K)
            (s₂.trans (.step (.retSeqRet _ T U K) (.refl _)))))
      | letSeq s s' M N₁ N₂ =>
        obtain ⟨n₁, n₂, TM, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ TM h₁ (.cons (.letSeqBind (Env.split s ρ)
          (Env.split s' (Env.split s ρ).ρ₂) N₁ (Bool.and_right (Bool.and_left h))
          N₂ (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ T h₃ (.cons (.letSeqWrap (Env.split s ρ)
          (Env.split s' (Env.split s ρ).ρ₂)) K)
        exact .step (.evalLetSeq s s' M N₁ N₂ h ρ K)
          (s₁.trans (.step (.retLetSeqBind _ _ N₁ _ N₂ _ TM K)
            (s₂.trans (.step (.retLetSeqWrap _ _ T K) (.refl _)))))
      | awaitQ hA t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons (.awaitBind hA) K)
        have s₂ := ih n₃ (by omega) _ T' h₃ K
        exact .step (.evalAwaitQ hA t h ρ K) (s₁.trans (.step (.retAwaitBind hA T K) s₂))
      | expose hF t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons (.exposeBind hF) K)
        have s₂ := ih n₃ (by omega) _ T' h₃ K
        exact .step (.evalExpose hF t h ρ K) (s₁.trans (.step (.retExposeBind hF T K) s₂))
      | assocL t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons .assocLBind K)
        have s₂ := ih n₃ (by omega) _ T' h₃ K
        exact .step (.evalAssocL t h ρ K) (s₁.trans (.step (.retAssocLBind T K) s₂))
      | assocR t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons .assocRBind K)
        have s₂ := ih n₃ (by omega) _ T' h₃ K
        exact .step (.evalAssocR t h ρ K) (s₁.trans (.step (.retAssocRBind T K) s₂))
      | interch t =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T h₁ (.cons .interchBind K)
        have s₂ := ih n₃ (by omega) _ T' h₃ K
        exact .step (.evalInterch t h ρ K) (s₁.trans (.step (.retInterchBind T K) s₂))
      | mux s c t₀ t₁ =>
        obtain ⟨n₁, n₂, Tc, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T₀, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        obtain ⟨n₅, n₆, T₁, hn₅, _, h₅, h₆⟩ := runsN_call_inv h₄
        obtain ⟨n₇, n₈, T, hn₇, _, h₇, h₈⟩ := runsN_call_inv h₆
        have hret := runsN_ret_inv h₈
        rw [hret]
        have s₁ := ih n₁ hn₁ _ Tc h₁ (.cons (.muxEvalT0 (Env.split s ρ) t₀
          (Bool.and_right (Bool.and_left h)) t₁ (Bool.and_right h)) K)
        have s₂ := ih n₃ (by omega) _ T₀ h₃ (.cons (.muxEvalT1 (Env.split s ρ) Tc t₁
          (Bool.and_right h)) K)
        have s₃ := ih n₅ (by omega) _ T₁ h₅ (.cons (.muxBind _ Tc T₀) K)
        have s₄ := ih n₇ (by omega) _ T h₇ (.cons (.wrapPlan _) K)
        exact .step (.evalMux s c t₀ t₁ h ρ K)
          (s₁.trans (.step (.retMuxEvalT0 _ t₀ _ t₁ _ Tc K)
            (s₂.trans (.step (.retMuxEvalT1 _ Tc t₁ _ T₀ K)
              (s₃.trans (.step (.retMuxBind _ Tc T₀ T₁ K)
                (s₄.trans (.step (.retWrapPlan _ T K) (.refl _)))))))))
    | ap f v =>
      cases f with
      | lam t h ρ =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.apLam t h ρ v K) (ih n₁ hn₁ _ T h₁ K)
      | prim g =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.apPrim g v K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.apGate g v) K)).trans (.step (.retApGate g v D K) (.refl _)))
      | castv _ _ hn ha hb =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.apCastv _ _ hn ha hb v K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.apCast _ _ hn ha hb v) K)).trans
            (.step (.retApCast _ _ hn ha hb v D K) (.refl _)))
      | exposed hF f he =>
        obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, LR, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        obtain ⟨n₅, n₆, D, hn₅, _, h₅, h₆⟩ := runsN_call_inv h₄
        have hret := runsN_ret_inv h₆
        rw [hret]
        have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.apExposedSplit hF f he v) K)
        have s₂ := ih n₃ (by omega) _ LR h₃ (.cons (.apExposedSplitDone hF f he v) K)
        have s₃ := ih n₅ (by omega) _ D h₅ (.cons (.apExposedRead hF f he v LR.1) K)
        exact .step (.apExposed hF f he v K)
          (s₁.trans (.step (.retApExposedSplit hF f he v P K)
            (s₂.trans (.step (.retApExposedSplitDone hF f he v LR K)
              (s₃.trans (.step (.retApExposedRead hF f he v LR.1 D K) (.refl _)))))))
      | formal _ _ =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.apFormal _ _ v K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.apFormal _ _ v) K)).trans
            (.step (.retApFormal _ _ v D K) (.refl _)))
    | bind T κ =>
      cases T with
      | ret v =>
        obtain ⟨n₁, n₂, T', hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.bindRet v κ K) (ih n₁ hn₁ _ T' h₁ K)
      | pre P T =>
        obtain ⟨n₁, n₂, T', hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.bindPre P T κ K)
          ((ih n₁ hn₁ _ T' h₁ (.cons (.bindPre P) K)).trans (.step (.retBindPre P T' K) (.refl _)))
      | post T P =>
        obtain ⟨n₁, n₂, T', hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.bindPost T P κ K)
          ((ih n₁ hn₁ _ T' h₁ (.cons (.bindPost P) K)).trans (.step (.retBindPost P T' K) (.refl _)))
      | keep k T hn he =>
        obtain ⟨n₁, n₂, T', hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.bindKeep k T hn he κ K)
          ((ih n₁ hn₁ _ T' h₁ (.cons (.bindKeep k hn he) K)).trans
            (.step (.retBindKeep k hn he T' K) (.refl _)))
      | case T₀ T₁ hn he =>
        obtain ⟨n₁, n₂, T₀', hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, T₁', hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        rw [hret]
        have s₁ := ih n₁ hn₁ _ T₀' h₁ (.cons (.bindCaseL T₁ κ hn he) K)
        have s₂ := ih n₃ (by omega) _ T₁' h₃ (.cons (.bindCaseR T₀' hn he) K)
        exact .step (.bindCase T₀ T₁ hn he κ K)
          (s₁.trans (.step (.retBindCaseL T₁ κ hn he T₀' K)
            (s₂.trans (.step (.retBindCaseR T₀' T₁' hn he K) (.refl _)))))
    | invoke κ v =>
      cases κ with
      | appArg g =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.invokeAppArg g v K) (ih n₁ hn₁ _ T h₁ K)
      | appFun Tx =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.invokeAppFun Tx v K)
          ((ih n₁ hn₁ _ T h₁ (.cons .swapIOFrame K)).trans (.step (.retSwapIO T K) (.refl _)))
      | pairL U =>
        obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        rw [hret]
        exact .step (.invokePairL U v K)
          ((ih n₁ hn₁ _ T h₁ (.cons .swapIOFrame K)).trans (.step (.retSwapIO T K) (.refl _)))
      | pairR v₁ =>
        have hret := runsN_ret_inv hr
        rw [hret]
        exact .step (.invokePairR v₁ v K) (.refl _)
      | letUnit N hN ρ =>
        cases v with
        | unit =>
          obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          have hret := runsN_ret_inv h₂
          rw [hret]
          exact .step (.invokeLetUnit N hN ρ K)
            ((ih n₁ hn₁ _ T h₁ (.cons (.castPlanFrame _ _) K)).trans
              (.step (.retCastPlan _ _ T K) (.refl _)))
      | letPair N hN ρ =>
        cases v with
        | pair v₁ v₂ hn he =>
          obtain ⟨n₁, n₂, T, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          have hret := runsN_ret_inv h₂
          rw [hret]
          exact .step (.invokeLetPair N hN ρ v₁ v₂ hn he K) (ih n₁ hn₁ _ T h₁ K)
      | letSeq κ η =>
        cases v with
        | seqv L R =>
          obtain ⟨n₁, n₂, TL, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, TR, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄
          subst hret
          have s₁ := ih n₁ hn₁ _ TL h₁ (.cons (.letSeqInvokeR R η) K)
          have s₂ := ih n₃ (by omega) _ TR h₃ (.cons (.letSeqInvokeRet TL) K)
          exact .step (.invokeLetSeq κ η L R K)
            (s₁.trans (.step (.retLetSeqInvokeR R η TL K)
              (s₂.trans (.step (.retLetSeqInvokeRet TL TR K) (.refl _)))))
      | await hA =>
        cases v with
        | seqv L R =>
          obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, T, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄
          subst hret
          have s₁ := ih n₁ hn₁ _ D h₁ (.cons (.awaitBindPair hA L R) K)
          have s₂ := ih n₃ (by omega) _ T h₃ (.cons (.awaitPlanFrame hA L D) K)
          exact .step (.invokeAwait hA L R K)
            (s₁.trans (.step (.retAwaitBindPair hA L R D K)
              (s₂.trans (.step (.retAwaitPlan hA L D T K) (.refl _)))))
      | expose hF =>
        have hret := runsN_ret_inv hr
        subst hret
        exact .step (.invokeExpose hF v K) (.refl _)
      | assocL =>
        cases v with
        | seqv P T =>
          obtain ⟨n₁, n₂, LR, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          have hret := runsN_ret_inv h₂
          subst hret
          exact .step (.invokeAssocL P T K)
            ((ih n₁ hn₁ _ LR h₁ (.cons (.assocLSplit T) K)).trans
              (.step (.retAssocLSplit T LR K) (.refl _)))
      | assocR =>
        cases v with
        | seqv L P =>
          obtain ⟨n₁, n₂, RT, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          have hret := runsN_ret_inv h₂
          subst hret
          exact .step (.invokeAssocR L P K)
            ((ih n₁ hn₁ _ RT h₁ (.cons (.assocRSplit L) K)).trans
              (.step (.retAssocRSplit L RT K) (.refl _)))
      | interch =>
        cases v with
        | pair v₁ v₂ hn he =>
          cases v₁ with
          | seqv L R =>
            cases v₂ with
            | seqv M N =>
              obtain ⟨n₁, n₂, LM, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
              obtain ⟨n₃, n₄, RN, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
              have hret := runsN_ret_inv h₄
              subst hret
              have s₁ := ih n₁ hn₁ _ LM h₁ (.cons (.interchBindR R M N hn he) K)
              have s₂ := ih n₃ (by omega) _ RN h₃ (.cons (.interchRet LM hn he) K)
              exact .step (.invokeInterch L R M N hn he K)
                (s₁.trans (.step (.retInterchBindR R M N hn he LM K)
                  (s₂.trans (.step (.retInterchRet LM hn he RN K) (.refl _)))))
      | mux T₀ T₁ =>
        cases v with
        | wire k =>
          have hret := runsN_ret_inv hr
          subst hret
          exact .step (.invokeMux T₀ T₁ K) (.refl _)
    | split T =>
      cases T with
      | ret v =>
        cases v with
        | seqv L R =>
          have hret := runsN_ret_inv hr
          subst hret
          exact .step (.splitRet L R K) (.refl _)
      | pre P T =>
        obtain ⟨n₁, n₂, LR, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        subst hret
        exact .step (.splitPre P T K)
          ((ih n₁ hn₁ _ LR h₁ (.cons (.splitPre P) K)).trans
            (.step (.retSplitPre P LR K) (.refl _)))
      | post T P =>
        obtain ⟨n₁, n₂, LR, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        subst hret
        exact .step (.splitPost T P K)
          ((ih n₁ hn₁ _ LR h₁ (.cons (.splitPost P) K)).trans
            (.step (.retSplitPost P LR K) (.refl _)))
      | keep k T hn he =>
        obtain ⟨n₁, n₂, LR, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂
        subst hret
        exact .step (.splitKeep k T hn he K)
          ((ih n₁ hn₁ _ LR h₁ (.cons (.splitKeep k hn he) K)).trans
            (.step (.retSplitKeep k hn he LR K) (.refl _)))
      | case T₀ T₁ hn he =>
        obtain ⟨n₁, n₂, LR₀, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, LR₁, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄
        subst hret
        have s₁ := ih n₁ hn₁ _ LR₀ h₁ (.cons (.splitCaseL T₁ hn he) K)
        have s₂ := ih n₃ (by omega) _ LR₁ h₃ (.cons (.splitCaseR LR₀.1 LR₀.2 hn he) K)
        exact .step (.splitCase T₀ T₁ hn he K)
          (s₁.trans (.step (.retSplitCaseL T₁ hn he LR₀ K)
            (s₂.trans (.step (.retSplitCaseR LR₀.1 LR₀.2 hn he LR₁ K) (.refl _)))))
    | read T =>
      cases T with
      | ret v =>
        cases v with
        | unit =>
          have hret := runsN_ret_inv hr; subst hret
          exact .step (.readUnit K) (.refl _)
        | bitw =>
          have hret := runsN_ret_inv hr; subst hret
          exact .step (.readBitw K) (.refl _)
        | wire _ =>
          have hret := runsN_ret_inv hr; rw [hret]
          exact .step (.readWire _ K) (.refl _)
        | pair v₁ v₂ hn he =>
          obtain ⟨n₁, n₂, D₁, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D₂, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ D₁ h₁ (.cons (.readPairR v₁ v₂ hn) K)
          have s₂ := ih n₃ (by omega) _ D₂ h₃ (.cons (.readPairWrap v₁ v₂ hn D₁) K)
          exact .step (.readPair v₁ v₂ hn he K)
            (s₁.trans (.step (.retReadPairR v₁ v₂ hn D₁ K)
              (s₂.trans (.step (.retReadPairWrap v₁ v₂ hn D₁ D₂ K) (.refl _)))))
        | seqv L R =>
          obtain ⟨n₁, n₂, DL, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, DR, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ DL h₁ (.cons (.readSeqR L R) K)
          have s₂ := ih n₃ (by omega) _ DR h₃ (.cons (.readSeqWrap L DL) K)
          exact .step (.readSeqv L R K)
            (s₁.trans (.step (.retReadSeqR L R DL K)
              (s₂.trans (.step (.retReadSeqWrap L DL DR K) (.refl _)))))
        | lam t h ρ =>
          obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.readArrowRead (.lam t h ρ)) K)
          have s₂ := ih n₃ (by omega) _ D h₃ (.cons (.readArrowWrap (.lam t h ρ)) K)
          exact .step (.readLam t h ρ K)
            (s₁.trans (.step (.retReadArrowRead (.lam t h ρ) P K)
              (s₂.trans (.step (.retReadArrowWrap (.lam t h ρ) D K) (.refl _)))))
        | prim g =>
          obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.readArrowRead (.prim g)) K)
          have s₂ := ih n₃ (by omega) _ D h₃ (.cons (.readArrowWrap (.prim g)) K)
          exact .step (.readPrim g K)
            (s₁.trans (.step (.retReadArrowRead (.prim g) P K)
              (s₂.trans (.step (.retReadArrowWrap (.prim g) D K) (.refl _)))))
        | castv a b hn ha hb =>
          obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.readArrowRead (.castv a b hn ha hb)) K)
          have s₂ := ih n₃ (by omega) _ D h₃ (.cons (.readArrowWrap (.castv a b hn ha hb)) K)
          exact .step (.readCastv a b hn ha hb K)
            (s₁.trans (.step (.retReadArrowRead (.castv a b hn ha hb) P K)
              (s₂.trans (.step (.retReadArrowWrap (.castv a b hn ha hb) D K) (.refl _)))))
        | exposed hF f he =>
          obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.readArrowRead (.exposed hF f he)) K)
          have s₂ := ih n₃ (by omega) _ D h₃ (.cons (.readArrowWrap (.exposed hF f he)) K)
          exact .step (.readExposed hF f he K)
            (s₁.trans (.step (.retReadArrowRead (.exposed hF f he) P K)
              (s₂.trans (.step (.retReadArrowWrap (.exposed hF f he) D K) (.refl _)))))
        | formal A B =>
          obtain ⟨n₁, n₂, P, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
          obtain ⟨n₃, n₄, D, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
          have hret := runsN_ret_inv h₄; subst hret
          have s₁ := ih n₁ hn₁ _ P h₁ (.cons (.readArrowRead (.formal A B)) K)
          have s₂ := ih n₃ (by omega) _ D h₃ (.cons (.readArrowWrap (.formal A B)) K)
          exact .step (.readFormal A B K)
            (s₁.trans (.step (.retReadArrowRead (.formal A B) P K)
              (s₂.trans (.step (.retReadArrowWrap (.formal A B) D K) (.refl _)))))
      | pre P T =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂; subst hret
        exact .step (.readPre P T K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.readPre P) K)).trans (.step (.retReadPre P D K) (.refl _)))
      | post T P =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂; subst hret
        exact .step (.readPost T P K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.readPost P T.inv) K)).trans
            (.step (.retReadPost P T.inv D K) (.refl _)))
      | keep k T hn he =>
        obtain ⟨n₁, n₂, D, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        have hret := runsN_ret_inv h₂; subst hret
        exact .step (.readKeep k T hn he K)
          ((ih n₁ hn₁ _ D h₁ (.cons (.readKeep k hn) K)).trans
            (.step (.retReadKeep k hn D K) (.refl _)))
      | case T₀ T₁ hn he =>
        obtain ⟨n₁, n₂, D₀, hn₁, _, h₁, h₂⟩ := runsN_call_inv hr
        obtain ⟨n₃, n₄, D₁, hn₃, _, h₃, h₄⟩ := runsN_call_inv h₂
        have hret := runsN_ret_inv h₄; subst hret
        have s₁ := ih n₁ hn₁ _ D₀ h₁ (.cons (.readCaseR T₁ hn) K)
        have s₂ := ih n₃ (by omega) _ D₁ h₃ (.cons (.readCaseWrap D₀ hn) K)
        exact .step (.readCase T₀ T₁ hn he K)
          (s₁.trans (.step (.retReadCaseR T₁ hn D₀ K)
            (s₂.trans (.step (.retReadCaseWrap D₀ hn D₁ K) (.refl _)))))

/-- Any big-step rule run `Runs c.rule r` is simulated by finitely many `CEKStep` transitions
from any continuation stack `K`. -/
theorem cmd_runs_to_cek {c : Cmd} {r : c.Reply} (h : Runs c.rule r)
    {w : Nat} (K : CEKStack c.kind w) :
    CEKState.CEKStar (.cmd c K) (.ret (c.toAns r) K) := by
  obtain ⟨n, hn⟩ := runs_to_runsN h
  exact cmd_runsN_to_cek n c r hn K

/-- Starting from `cekInit t`, the first-order CEK machine reaches `.ret D .nil` whenever
`Runs (normalize t) D`. -/
theorem cek_reaches_normalize {Γ : Ctx} {A : Ty} (t : Term .q Γ A) {D : Circ (normWidth t)}
    (h : Runs (normalize t) D) :
    CEKState.CEKStar (cekInit t) (.ret D .nil) := by
  cases h with
  | call _ _ T _ h₁ h₂ =>
    cases h₂ with
    | call _ _ D' _ h₃ h₄ =>
      cases h₄ with
      | ret =>
        have s₁ := cmd_runs_to_cek h₁ (.cons (.rootRead (k := normWidth t) rfl) .nil)
        have s₂ := cmd_runs_to_cek h₃ (castReadStack T rfl (.nil (w := normWidth t)))
        exact s₁.trans (.step (.retRootRead rfl T .nil) s₂)

/-- **Termination and exact agreement of the first-order CEK machine**:
for every pure derivation `t`, the CEK compiler terminates for every sufficiently large
step budget, produces the exact same `Compiled` circuit as `compileQ`, and therefore
denotes `denoteQ t`. -/
theorem cek_terminates_and_agrees {Γ : Ctx} {A : Ty} (t : Term .q Γ A) :
    ∃ N, ∀ fuel, N ≤ fuel → ∃ c : Compiled Γ A,
      cekCompileQ fuel t = .ok c ∧
      (∀ fuel' c', compileQ fuel' t = .ok c' → c = c') ∧
      (∀ (K : Type) [Scalar K] [GateInterp K]
         (y : Basis (outputs Γ A)) (x : Basis (inputs Γ A)),
        (c.circ.denote : Mat K _ _) y (Basis.append x (zeroIn c.z)) = (denoteQ t : Mat K _ _) y x) := by
  obtain ⟨D, hD⟩ := normalize_runs t
  obtain ⟨N, hN⟩ := CEKState.runFuel_eq_of_cekStar_final (cek_reaches_normalize t hD)
  refine ⟨N, fun fuel hf => ?_⟩
  let c : Compiled Γ A := ⟨t.zctx.length, arrange t D, t.zctx_length⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · unfold cekCompileQ cekNormalizeExec
    rw [hN fuel hf]
  · intro fuel' c' hc'
    obtain ⟨D', hD', rfl⟩ := compileQ_runs hc'
    have hEq := Runs.unique hD hD'
    subst hEq
    rfl
  · intro K _ _ y x
    obtain ⟨N', hN'⟩ := exec_of_runs hD
    have hcomp : compileQ N' t = .ok c := by
      unfold compileQ normalizeExec
      rw [hN' N' (Nat.le_refl N')]
    exact compileQ_denote (K := K) hcomp y x

end Qif
