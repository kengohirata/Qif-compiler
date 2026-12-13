import QifProof.Semantics.Pure

/-!
# `simplify` preserves the pure semantics exactly (T12)

* `Term.sem_substAt` — **positional substitution lemma**: substituting `N` for the variable
  marked by `p` contracts the variable's ports with `N`'s result ports; the context assignment is
  only re-associated (no environment position is renumbered).
* `Term.sem_beta` (R2), `Term.sem_pairBeta` (R3), `Term.sem_pushMux` (R1).
* `Term.sem_simp1M`, `Term.sem_simpLoop` and **`denoteQ_simplify`**:
  `⟦simplify budget t⟧_Q = ⟦t⟧_Q` for every pure derivation and every budget.
-/

namespace Qif

open Basis (split append)

section
variable {K : Type} [Scalar K] [GateInterp K]

omit [GateInterp K] in
theorem K_mul_right_comm (a b c : K) : a * b * c = a * c * b := by grind
omit [GateInterp K] in
theorem K_mul_assoc (a b c : K) : a * b * c = a * (b * c) := by grind
omit [GateInterp K] in
theorem K_mul_comm (a b : K) : a * b = b * a := by grind

omit [GateInterp K] in
/-- A tensor-type (or seq-type) assignment sum splits into its two components. -/
theorem asum_tensor (A B : Ty) (f : Asn (.tensor A B) → K) :
    asum (.tensor A B) f = asum A (fun x => asum B (fun y => f (append x.1 y.1, append x.2 y.2))) := by
  simp only [asum]
  show bsum (A.ports true ++ B.ports true) (fun p => bsum (A.ports false ++ B.ports false)
    (fun n => f (p, n))) = _
  rw [bsum_append]
  apply bsum_congr; intro p₁
  rw [bsum_comm, bsum_append]
  apply bsum_congr; intro n₁
  exact bsum_comm _ _ _

omit [GateInterp K] in
theorem asum_seq (A B : Ty) (f : Asn (.seq A B) → K) :
    asum (.seq A B) f = asum A (fun x => asum B (fun y => f (append x.1 y.1, append x.2 y.2))) :=
  asum_tensor A B f

namespace Term

open Split

/-! ## The positional substitution lemma -/

/-- **Substitution lemma.** -/
theorem sem_substAtM : {m : Mode} → {Δ Δ' Γ Γ₂ : Ctx} → {a b : Ty} → (p : Split Δ [a] Δ') →
    (M : Term m Δ b) → (hm : m = .q) → (N : Term .q Γ₂ a) → (s : Split Γ Δ' Γ₂) →
    (ρ : CAsn Γ) → (β : Asn b) →
    (sem (substAtM p M hm N s) ρ β : K) =
      asum a (fun α => sem M (p.join (α, ()) (s.pl ρ)) β * sem N (s.pr ρ) α)
  | _, _, _, _, _, _, _, .left .nil, .var _ _, rfl, N, s, ρ, β => by
    show sem (substVar (.left .nil) N s) ρ β =
      asum _ (fun α => (if β = α then (1 : K) else 0) * sem N (s.pr ρ) α)
    simp only [substVar, sem_castCtx, K_ite_mul, K_one_mul, K_zero_mul, asum_ite_eq']
    rw [pr_nilLeft]
  | _, _, _, _, _, _, _, .right q, .var _ _, rfl, _, _, _, _ => nomatch q
  | _, _, _, _, _, _, _, p, .unit, rfl, _, _, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .gate _, rfl, _, _, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .inj .., rfl, _, _, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .cast .., rfl, _, _, _, _ => nomatch p
  | _, _, _, _, Γ₂, _, _, p, .exch e M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem, Exchange.act_comp]
    rw [sem_substAtM (e.pull p).p M rfl N (cat (e.pull p).X Γ₂)]
    rw [Exchange.merge_act, Exchange.appendRight_act, pl_join, pr_join]
    apply asum_congr; intro α
    rw [Exchange.pull_act]
  | _, _, _, _, _, _, _, p, .lam M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]
    rw [sem_substAtM (.right p) M rfl N (.left s)]
    rfl
  | _, _, _, _, _, _, _, p, .app s₁ f x, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ f rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      conv => lhs; rw [asum_comm]
      exact asum_congr fun _ => asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      simp only [sem, sem_substAtM p₂ x rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
        asum_mul_left, asum_mul_right]
      conv => lhs; rw [asum_comm]
      exact asum_congr fun _ => asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .pair s₁ f x, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ f rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      exact asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      simp only [sem, sem_substAtM p₂ x rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
        asum_mul_left]
      exact asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .seq s₁ f x, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ f rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      exact asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      simp only [sem, sem_substAtM p₂ x rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
        asum_mul_left]
      exact asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .letUnit s₁ f x, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ f rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      exact asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      simp only [sem, sem_substAtM p₂ x rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
        asum_mul_left]
      exact asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .letPair s₁ f x, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ f rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      conv => lhs; rw [asum_comm]
      exact asum_congr fun _ => asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      simp only [sem, sem_substAtM (.right (.right p₂)) x rfl N, pl_comm, pr_comm, join_right,
        pl_left, pr_left, r1, r2, r3, locate_inr hL, asum_mul_left, asum_mul_right]
      conv => lhs; rw [asum_comm]
      exact asum_congr fun _ => asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .letSeq s₁ s₂ M₀ N₁ N₂, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s t ρ
      simp only [sem, sem_substAtM p₁ M₀ rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      conv => lhs; rw [asum_comm]
      exact asum_congr fun _ => asum_congr fun _ => by grind
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s t ρ
      rcases hL₂ : locate p₂ s₂ with ⟨_, pa, t₂⟩ | ⟨_, pb, t₂⟩
      · obtain ⟨q1, q2, q3⟩ := rotL_sem (rotR s t).inner t₂ ((rotR s t).out.pl ρ)
        simp only [hL₂, sem, sem_substAtM (.right pa) N₁ rfl N, pl_comm, pr_comm, join_right,
          pl_left, pr_left, q1, q2, q3, r1, r2, r3, locate_inr hL, locate_inl hL₂,
          asum_mul_left, asum_mul_right]
        conv => lhs; rw [asum_comm]
        exact asum_congr fun _ => asum_congr fun _ => by grind
      · obtain ⟨q1, q2, q3⟩ := rotR_sem (rotR s t).inner t₂ ((rotR s t).out.pl ρ)
        simp only [hL₂, sem, sem_substAtM (.right pb) N₂ rfl N, pl_comm, pr_comm, join_right,
          pl_left, pr_left, q1, q2, q3, r1, r2, r3, locate_inr hL, locate_inr hL₂,
          asum_mul_left, asum_mul_right]
        conv => lhs; rw [asum_comm]
        exact asum_congr fun _ => asum_congr fun _ => by grind
  | _, _, _, _, _, _, _, p, .awaitQ h M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]; exact sem_substAtM p M rfl N s ρ β
  | _, _, _, _, _, _, _, p, .expose h M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]; exact sem_substAtM p M rfl N s ρ _
  | _, _, _, _, _, _, _, p, .assocL M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]; exact sem_substAtM p M rfl N s ρ _
  | _, _, _, _, _, _, _, p, .assocR M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]; exact sem_substAtM p M rfl N s ρ _
  | _, _, _, _, _, _, _, p, .interch M, rfl, N, s, ρ, β => by
    simp only [substAtM, sem]; exact sem_substAtM p M rfl N s ρ _
  | _, _, _, _, _, _, _, p, .mux s₁ c t e, rfl, N, s, ρ, β => by
    simp only [substAtM]
    rcases hL : locate p s₁ with ⟨_, p₁, u⟩ | ⟨_, p₂, u⟩
    · obtain ⟨r1, r2, r3⟩ := rotL_sem s u ρ
      simp only [sem, sem_substAtM p₁ c rfl N, r1, r2, r3, locate_inl hL,
        asum_mul_right]
      exact asum_congr fun _ => K_mul_right_comm _ _ _
    · obtain ⟨r1, r2, r3⟩ := rotR_sem s u ρ
      by_cases hq : (split β.1).2.1 = 0
      · simp only [sem, sem_substAtM p₂ t rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
          hq, ite_true, asum_mul_left]
        exact asum_congr fun _ => by grind
      · simp only [sem, sem_substAtM p₂ e rfl N, pl_comm, pr_comm, r1, r2, r3, locate_inr hL,
          hq, ite_false, asum_mul_left]
        exact asum_congr fun _ => by grind

theorem sem_substAt {Δ Δ' Γ Γ₂ : Ctx} {a b : Ty} (p : Split Δ [a] Δ') (M : Term .q Δ b)
    (N : Term .q Γ₂ a) (s : Split Γ Δ' Γ₂) (ρ : CAsn Γ) (β : Asn b) :
    (sem (substAt p M N s) ρ β : K) =
      asum a (fun α => sem M (p.join (α, ()) (s.pl ρ)) β * sem N (s.pr ρ) α) :=
  sem_substAtM p M rfl N s ρ β

/-! ## R2: β -/

theorem sem_subst {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) (M : Term .q (a :: Γ₁) b)
    (N : Term .q Γ₂ a) (ρ : CAsn Γ) (β : Asn b) :
    (sem (subst s M N) ρ β : K) = asum a (fun α => sem M (α, s.pl ρ) β * sem N (s.pr ρ) α) := by
  simp only [subst, sem_substAt, join_left, join_allRight]

theorem sem_app_lam {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (s : Split Γ Γ₁ Γ₂) (M : Term .q (a :: Γ₁) b)
    (N : Term .q Γ₂ a) (ρ : CAsn Γ) (β : Asn b) :
    (sem (.app s (.lam M) N) ρ β : K) = asum a (fun α => sem M (α, s.pl ρ) β * sem N (s.pr ρ) α) := by
  simp only [sem, Basis.split_append]

/-- **R2 (β) is exact.** -/
theorem sem_beta {Γ Γ₁ Γ₂ : Ctx} {a b : Ty} (budget : Nat) (s : Split Γ Γ₁ Γ₂)
    (f : Term .q Γ₁ (.arr a b)) (x : Term .q Γ₂ a) (ρ : CAsn Γ) (β : Asn b) :
    (sem (beta budget s f x) ρ β : K) = sem (.app s f x) ρ β := by
  unfold beta
  split
  · dsimp only
    split
    · rw [sem_subst, sem_app_lam]
    · rfl
  · rfl

/-! ## R3: pair β -/

/-- **R3 (pair β) is exact.** -/
theorem sem_pairBeta {Γ : Ctx} {c : Ty} (t t' : Term .q Γ c) (h : pairBeta? t = some t')
    (ρ : CAsn Γ) (β : Asn c) : (sem t' ρ β : K) = sem t ρ β := by
  unfold pairBeta? at h
  split at h
  · cases h
    simp only [sem_subst, sem_substAt, join_right, join_left, join_allRight, pl_left, pr_left,
      pl_comm, pr_comm, rotR_inner_pl, rotR_inner_pr, rotR_out_pr]
    simp only [sem, asum_tensor, Basis.split_append, asum_mul_right]
    exact asum_congr fun _ => asum_congr fun _ => by grind
  · cases h

/-! ## R1: pushing an application into `mux` -/

theorem prod_eta {α β : Type} (p : α × β) : (p.1, p.2) = p := rfl

/-- The core of R1: `let h ◁ q = mux c t e in (h x ◁ q)` and `mux c (t x) (e x)` have the same
tensor (the two arm applications share the resources of `x`). -/
theorem sem_pushMuxQ (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γx : Ctx} {a c d : Ty}
    (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q)
    (t e : Term .q Δ (.arr a c)) (s₀ : Split Δ₁ [] Γx) (x : Term .q Γx a)
    (hA : Mode.admits .q (.arr a c) = true) (N₂ : Term .q (Q :: Θ) d) (u : Term .q Γ (.seq c d))
    (h : pushMuxQ budget s s' sc cc t e s₀ x N₂ = some u) (ρ : CAsn Γ) (β : Asn (.seq c d)) :
    (sem u ρ β : K) = sem (.letSeq s s' (.mux sc cc t e) (.app (.left s₀) (.var _ hA) x) N₂) ρ β := by
  unfold pushMuxQ at h
  split at h
  · cases h
    obtain ⟨r1, r2, r3⟩ := rotR_sem s sc ρ
    simp only [sem, sem_beta, pl_cast, pr_cast, CAsn.cast_rfl, pl_comm, pr_comm, r1, r2, r3,
      asum_seq, Basis.split_append, pl_left, pr_left]
    rw [pl_nilRight, pr_nilLeft, CAsn.cast_cast]
    simp only [prod_eta, K_mul_ite, K_mul_one, K_mul_zero, asum_ite_eq', asum_mul_left]
    rw [asum_comm]
    simp only [K_ite_mul, K_zero_mul, K_one_mul]
    by_cases hq : (split β.1).2.1 = 0
    · simp only [hq, ite_true]
      exact asum_congr fun _ => by simp only [K_mul_ite, K_mul_zero, asum_ite_eq']; grind
    · simp only [hq, ite_false]
      exact asum_congr fun _ => by simp only [K_mul_ite, K_mul_zero, asum_ite_eq']; grind
  · cases h

theorem sem_pushMuxVar (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γx Γf : Ctx} {A a c d : Ty}
    (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q)
    (x : Term .q Γx a) (N₂ : Term .q (Q :: Θ) d) (f : Term .q (A :: Γf) (.arr a c))
    (t e : Term .q Δ A) (s₀ : Split Δ₁ Γf Γx) (u : Term .q Γ (.seq c d))
    (h : pushMuxVar budget s s' sc cc x N₂ f t e s₀ = some u) (ρ : CAsn Γ) (β : Asn (.seq c d)) :
    (sem u ρ β : K) = sem (.letSeq s s' (.mux sc cc t e) (.app (.left s₀) f x) N₂) ρ β := by
  unfold pushMuxVar at h
  split at h
  · exact sem_pushMuxQ budget s s' sc cc _ _ _ x _ N₂ u h ρ β
  · cases h

theorem sem_pushMuxSplit (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γf Γx : Ctx} {A a c d : Ty}
    (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q)
    (t e : Term .q Δ A) (f : Term .q Γf (.arr a c)) (x : Term .q Γx a) (N₂ : Term .q (Q :: Θ) d)
    (sp : Split (A :: Δ₁) Γf Γx) (u : Term .q Γ (.seq c d))
    (h : pushMuxSplit budget s s' sc cc t e f x N₂ sp = some u) (ρ : CAsn Γ) (β : Asn (.seq c d)) :
    (sem u ρ β : K) = sem (.letSeq s s' (.mux sc cc t e) (.app sp f x) N₂) ρ β := by
  unfold pushMuxSplit at h
  split at h
  · exact sem_pushMuxVar budget s s' sc cc x N₂ _ t e _ u h ρ β
  · cases h

theorem sem_pushMuxArms (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ : Ctx} {A c d : Ty}
    (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q)
    (t e : Term .q Δ A) (N₂ : Term .q (Q :: Θ) d) (N₁ : Term .q (A :: Δ₁) c)
    (u : Term .q Γ (.seq c d)) (h : pushMuxArms budget s s' sc cc t e N₂ N₁ = some u)
    (ρ : CAsn Γ) (β : Asn (.seq c d)) :
    (sem u ρ β : K) = sem (.letSeq s s' (.mux sc cc t e) N₁ N₂) ρ β := by
  unfold pushMuxArms at h
  split at h
  · exact sem_pushMuxSplit budget s s' sc cc t e _ _ N₂ _ u h ρ β
  · cases h

theorem sem_pushMuxSeq (budget : Nat) {Γ Γ₁ Γ₂ Δ₁ Θ : Ctx} {A B c d : Ty} (s : Split Γ Γ₁ Γ₂)
    (s' : Split Γ₂ Δ₁ Θ) (M : Term .q Γ₁ (.seq A B)) (N₁ : Term .q (A :: Δ₁) c)
    (N₂ : Term .q (B :: Θ) d) (u : Term .q Γ (.seq c d))
    (h : pushMuxSeq budget s s' M N₁ N₂ = some u) (ρ : CAsn Γ) (β : Asn (.seq c d)) :
    (sem u ρ β : K) = sem (.letSeq s s' M N₁ N₂) ρ β := by
  unfold pushMuxSeq at h
  split at h
  · exact sem_pushMuxArms budget s s' _ _ _ _ _ N₁ u h ρ β
  · cases h

/-- **R1 (mux push) is exact.** -/
theorem sem_pushMux {Γ : Ctx} {b : Ty} (budget : Nat) (t t' : Term .q Γ b)
    (h : pushMux? budget t = some t') (ρ : CAsn Γ) (β : Asn b) :
    (sem t' ρ β : K) = sem t ρ β := by
  unfold pushMux? at h
  split at h
  · exact sem_pushMuxSeq budget _ _ _ _ _ t' h ρ β
  · cases h

/-! ## The passes -/

theorem sem_within {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a) (o : Option (Term .q Γ a))
    (h : ∀ t', o = some t' → ∀ ρ β, (sem t' ρ β : K) = sem t ρ β) (ρ : CAsn Γ) (β : Asn a) :
    (sem (within budget t o) ρ β : K) = sem t ρ β := by
  unfold within
  split
  · next t' =>
    split
    · exact h t' rfl ρ β
    · rfl
  · rfl

/-- One bottom-up pass is exact. -/
theorem sem_simp1M (budget : Nat) : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) →
    (hm : m = .q) → ∀ ρ β, (sem (simp1M budget t hm) ρ β : K) = sem t ρ β
  | _, _, _, .var .., rfl, ρ, β => by simp only [simp1M]
  | _, _, _, .unit, rfl, ρ, β => by simp only [simp1M]
  | _, _, _, .gate _, rfl, ρ, β => by simp only [simp1M]
  | _, _, _, .inj .., rfl, ρ, β => by simp only [simp1M]
  | _, _, _, .cast .., rfl, ρ, β => by simp only [simp1M]
  | _, _, _, .app s f x, rfl, ρ, β => by
    simp only [simp1M, sem_beta, sem, sem_simp1M budget f rfl, sem_simp1M budget x rfl]
  | _, _, _, .letSeq s s' M N₁ N₂, rfl, ρ, β => by
    simp only [simp1M]
    rw [sem_within budget _ _ (fun t' h ρ β => sem_pushMux budget _ t' h ρ β)]
    simp only [sem, sem_simp1M budget M rfl, sem_simp1M budget N₁ rfl, sem_simp1M budget N₂ rfl]
  | _, _, _, .exch e t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .lam t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .pair s t u, rfl, ρ, β => by
    simp only [simp1M, sem, sem_simp1M budget t rfl, sem_simp1M budget u rfl]
  | _, _, _, .seq s t u, rfl, ρ, β => by
    simp only [simp1M, sem, sem_simp1M budget t rfl, sem_simp1M budget u rfl]
  | _, _, _, .letUnit s t u, rfl, ρ, β => by
    simp only [simp1M, sem, sem_simp1M budget t rfl, sem_simp1M budget u rfl]
  | _, _, _, .letPair s t u, rfl, ρ, β => by
    simp only [simp1M]
    rw [sem_within budget _ _ (fun t' h ρ β => sem_pairBeta _ t' h ρ β)]
    simp only [sem, sem_simp1M budget t rfl, sem_simp1M budget u rfl]
  | _, _, _, .awaitQ _ t, rfl, ρ, β => by
    simp only [simp1M, sem]; exact sem_simp1M budget t rfl ρ β
  | _, _, _, .expose _ t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .assocL t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .assocR t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .interch t, rfl, ρ, β => by simp only [simp1M, sem, sem_simp1M budget t rfl]
  | _, _, _, .mux s c t e, rfl, ρ, β => by
    simp only [simp1M, sem, sem_simp1M budget c rfl, sem_simp1M budget t rfl,
      sem_simp1M budget e rfl]

theorem sem_simpLoop {Γ : Ctx} {a : Ty} (budget : Nat) :
    (n : Nat) → (t : Term .q Γ a) → ∀ ρ β, (sem (simpLoop budget n t) ρ β : K) = sem t ρ β
  | 0, t, ρ, β => rfl
  | n + 1, t, ρ, β => by
    simp only [simpLoop]
    split
    · rfl
    · rw [sem_simpLoop budget n, sem_simp1M budget t rfl]

end Term

/-- **T12: `simplify` preserves the pure denotational semantics exactly**, for every budget. -/
theorem denoteQ_simplify {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a) :
    (denoteQ (simplify budget t) : Mat K (inputs Γ a) (outputs Γ a)) = denoteQ t :=
  denoteQ_congr fun ρ β => Term.sem_simpLoop budget 8 t ρ β

/-- … and its tensor. -/
theorem sem_simplify {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a) (ρ : CAsn Γ)
    (β : Asn a) : (sem (simplify budget t) ρ β : K) = sem t ρ β :=
  Term.sem_simpLoop budget 8 t ρ β

end

end Qif
