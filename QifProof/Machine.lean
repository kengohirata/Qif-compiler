import Qif.Machine

/-!
# Progress, determinism and termination of the compilation machine

Headline theorems (`qif-machine.tex` §7, "Progress and determinism", "Termination and cost"):

* `Machine.step_deterministic` — the machine is deterministic (`step` is a function);
* `Machine.progress` — a configuration has no next step iff it is final (`⟨ret v, []⟩`); every
  non-final configuration steps, to exactly one successor;
* `Machine.steps_link` — `⟨link U w⃗, K⟩` closes the pending leaves one per step and returns
  `closeAll w⃗ U` after `|w⃗| + 1` steps;
* `Machine.steps_eval` — from `⟨eval D, K⟩` the machine returns `⟨ret (compile D), K⟩` to the
  **same** stack after exactly `cost D` steps (the tex cost formula);
* `Machine.run_eq_compile` — from the initial configuration the machine reaches the final
  configuration `⟨ret (compile D), []⟩` in exactly `cost D` steps and then stops;
* `Machine.terminates` — every configuration reachable from `⟨eval D, []⟩` reaches that unique
  final configuration in finitely many steps.
-/

namespace Qif

namespace Machine

open Circuit

variable {Γ₀ : Ctx} {a₀ : Ty}

/-! ## Determinism and progress -/

/-- The machine is deterministic: `step` is a function, so two successors coincide. -/
theorem step_deterministic {c c₁ c₂ : Config Γ₀ a₀} (h₁ : step c = some c₁)
    (h₂ : step c = some c₂) : c₁ = c₂ := by
  rw [h₁] at h₂; exact Option.some.inj h₂

/-- **Progress.** A configuration is stuck iff it is final. -/
theorem progress (c : Config Γ₀ a₀) : step c = none ↔ c.IsFinal := by
  cases c with
  | eval t K =>
    simp only [step, Config.IsFinal, iff_false]
    split <;> simp
  | ret v K =>
    cases K with
    | top => simp [step, Config.IsFinal]
    | frame ds k K => cases ds <;> simp [step, Config.IsFinal]
  | build b K => cases b <;> simp [step, Config.IsFinal]
  | link ws U fin K => cases ws <;> simp [step, Config.IsFinal]

/-- Every non-final configuration has exactly one successor. -/
theorem progress' (c : Config Γ₀ a₀) (h : ¬ c.IsFinal) : ∃ c', step c = some c' ∧
    ∀ c'', step c = some c'' → c'' = c' := by
  cases hs : step c with
  | none => exact absurd ((progress c).1 hs) h
  | some c' => exact ⟨c', rfl, fun c'' h'' => Option.some.inj h''.symm⟩

/-! ## Multi-step execution -/

theorem steps_zero (c : Config Γ₀ a₀) : steps 0 c = some c := rfl

theorem steps_succ (n : Nat) (c : Config Γ₀ a₀) : steps (n + 1) c = (step c).bind (steps n) := rfl

theorem steps_add (m n : Nat) (c : Config Γ₀ a₀) :
    steps (m + n) c = (steps m c).bind (steps n) := by
  induction m generalizing c with
  | zero => simp [steps]
  | succ m ih =>
    rw [Nat.add_right_comm, steps_succ, steps_succ]
    cases step c with
    | none => rfl
    | some c' => exact ih c'

theorem steps_of_step {c c' : Config Γ₀ a₀} (n : Nat) (h : step c = some c') :
    steps (n + 1) c = steps n c' := by
  rw [steps_succ, h]; rfl

/-! ## The link phase: one closure per step -/

/-- `⟨link U w⃗, K⟩` closes the leaves `w⃗` one at a time and returns the circuit of `closeAll`. -/
theorem steps_link {Γ : Ctx} {a : Ty} : (ws : Ports) → {xs ys : Ports} →
    (U : Circuit (ws ++ xs) (ws ++ ys)) →
    (fin : Circuit (xs ++ borrow ws) (ys ++ borrow ws) → Compiled Γ a) →
    (K : Stack Γ₀ a₀ Γ a) →
    steps (ws.length + 1) (.link ws U fin K) = some (.ret (fin (closeAll ws U)) K)
  | [], _, _, _, _, _ => rfl
  | w :: ws, xs, ys, U, fin, K => by
    rw [List.length_cons, steps_of_step _ rfl]
    exact steps_link ws (xs := xs ++ [w, w]) (ys := ys ++ [w, w]) _ _ K

/-! ## Evaluation of a derivation returns `compile` -/

theorem step_eval_leaf {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {v : Compiled Γ a}
    (h : view t = .leaf v) (K : Stack Γ₀ a₀ Γ a) : step (.eval t K) = some (.ret v K) := by
  simp only [step, h]

theorem step_eval_node {Γ Γc : Ctx} {a ac : Ty} {ps : List (Ctx × Ty)} {t : Term .q Γ a}
    {d : Term .q Γc ac} {ds : Ders ps} {k : Compiled Γc ac → Vals ps → Built Γ a}
    (h : view t = .node d ds k) (K : Stack Γ₀ a₀ Γ a) :
    step (.eval t K) = some (.eval d (.frame ds k K)) := by
  simp only [step, h]

theorem step_ret_nil {Γ Γc : Ctx} {a ac : Ty} (v : Compiled Γc ac)
    (k : Compiled Γc ac → Vals [] → Built Γ a) (K : Stack Γ₀ a₀ Γ a) :
    step (.ret v (.frame .nil k K)) = some (.build (k v .nil) K) := rfl

theorem step_ret_cons {Γ Γc Γd : Ctx} {a ac ad : Ty} {ps : List (Ctx × Ty)} (v : Compiled Γc ac)
    (d : Term .q Γd ad) (ds : Ders ps) (k : Compiled Γc ac → Vals ((Γd, ad) :: ps) → Built Γ a)
    (K : Stack Γ₀ a₀ Γ a) :
    step (.ret v (.frame (.cons d ds) k K)) =
      some (.eval d (.frame ds (fun v' vs => k v (.cons v' vs)) K)) := rfl

private theorem steps_leaf {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {v : Compiled Γ a}
    (h : view t = .leaf v) (K : Stack Γ₀ a₀ Γ a) : steps 1 (.eval t K) = some (.ret v K) := by
  rw [steps_of_step 0 (step_eval_leaf h K)]; rfl

/-- A rule with one premise and a non-cut build. -/
private theorem steps_node1 {Γ Γc : Ctx} {a ac : Ty} {t : Term .q Γ a} {d : Term .q Γc ac}
    {k : Compiled Γc ac → Vals [] → Built Γ a} {vd : Compiled Γc ac} {v : Compiled Γ a}
    (hv : view t = .node d .nil k) (hd : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γc ac),
      steps (cost d) (.eval d K) = some (.ret vd K))
    (hk : k vd .nil = .value v) (K : Stack Γ₀ a₀ Γ a) :
    steps (cost d + 3) (.eval t K) = some (.ret v K) := by
  rw [show cost d + 3 = (cost d + (0 + 1 + 1)) + 1 by omega, steps_of_step _ (step_eval_node hv K),
    steps_add, hd, Option.bind_some, steps_of_step _ (step_ret_nil _ _ _), hk]
  rfl

/-- A rule with two premises. -/
private theorem steps_node2 {Γ Γc Γd : Ctx} {a ac ad : Ty} {t : Term .q Γ a} {d : Term .q Γc ac}
    {e : Term .q Γd ad} {k : Compiled Γc ac → Vals [(Γd, ad)] → Built Γ a}
    {vd : Compiled Γc ac} {ve : Compiled Γd ad} {b : Built Γ a}
    (hv : view t = .node d (.cons e .nil) k)
    (hd : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γc ac), steps (cost d) (.eval d K) = some (.ret vd K))
    (he : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γd ad), steps (cost e) (.eval e K) = some (.ret ve K))
    (hk : k vd (.cons ve .nil) = b) (K : Stack Γ₀ a₀ Γ a) :
    steps (cost d + cost e + 3) (.eval t K) = some (.build b K) := by
  rw [show cost d + cost e + 3 = (cost d + ((cost e + (0 + 1)) + 1)) + 1 by omega,
    steps_of_step _ (step_eval_node hv K), steps_add, hd, Option.bind_some,
    steps_of_step _ (step_ret_cons _ _ _ _ _), steps_add, he, Option.bind_some,
    steps_of_step _ (step_ret_nil _ _ _)]
  subst hk; rfl

/-- A rule with three premises. -/
private theorem steps_node3 {Γ Γc Γd Γe : Ctx} {a ac ad ae : Ty} {t : Term .q Γ a}
    {d : Term .q Γc ac} {e : Term .q Γd ad} {f : Term .q Γe ae}
    {k : Compiled Γc ac → Vals [(Γd, ad), (Γe, ae)] → Built Γ a}
    {vd : Compiled Γc ac} {ve : Compiled Γd ad} {vf : Compiled Γe ae} {b : Built Γ a}
    (hv : view t = .node d (.cons e (.cons f .nil)) k)
    (hd : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γc ac), steps (cost d) (.eval d K) = some (.ret vd K))
    (he : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γd ad), steps (cost e) (.eval e K) = some (.ret ve K))
    (hf : ∀ {Γ₁ a₁} (K : Stack Γ₁ a₁ Γe ae), steps (cost f) (.eval f K) = some (.ret vf K))
    (hk : k vd (.cons ve (.cons vf .nil)) = b) (K : Stack Γ₀ a₀ Γ a) :
    steps (cost d + cost e + cost f + 4) (.eval t K) = some (.build b K) := by
  rw [show cost d + cost e + cost f + 4 =
      (cost d + ((cost e + ((cost f + (0 + 1)) + 1)) + 1)) + 1 by omega,
    steps_of_step _ (step_eval_node hv K), steps_add, hd, Option.bind_some,
    steps_of_step _ (step_ret_cons _ _ _ _ _), steps_add, he, Option.bind_some,
    steps_of_step _ (step_ret_cons _ _ _ _ _), steps_add, hf, Option.bind_some,
    steps_of_step _ (step_ret_nil _ _ _)]
  subst hk; rfl

private theorem steps_build_value {Γ : Ctx} {a : Ty} (v : Compiled Γ a) (K : Stack Γ₀ a₀ Γ a) :
    steps 1 (.build (.value v) K) = some (.ret v K) := rfl

private theorem steps_build_cut {Γ : Ctx} {a : Ty} {xs ys : Ports} (ws : Ports)
    (U : Circuit (ws ++ xs) (ws ++ ys))
    (fin : Circuit (xs ++ borrow ws) (ys ++ borrow ws) → Compiled Γ a) (K : Stack Γ₀ a₀ Γ a) :
    steps (ws.length + 2) (.build (.cut ws U fin) K) = some (.ret (fin (closeAll ws U)) K) := by
  rw [steps_of_step _ rfl]; exact steps_link ws U fin K

/-- Generalised over the mode for structural recursion. -/
private theorem steps_evalM : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) →
    (h : m = .q) → ∀ {Γ₀ : Ctx} {a₀ : Ty} (K : Stack Γ₀ a₀ Γ a),
    steps (costM t h) (.eval (h ▸ t) K) = some (.ret (compileM t h) K)
  | _, _, _, .var a _, rfl, _, _, K => steps_leaf rfl K
  | _, _, _, .unit, rfl, _, _, K => steps_leaf rfl K
  | _, _, _, .gate _, rfl, _, _, K => steps_leaf rfl K
  | _, _, _, .inj .., rfl, _, _, K => steps_leaf rfl K
  | _, _, _, .cast .., rfl, _, _, K => steps_leaf rfl K
  | _, _, _, .exch _ t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .lam t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .awaitQ _ t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .expose _ t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .assocL t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .assocR t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .interch t, rfl, _, _, K => steps_node1 rfl (steps_evalM t rfl) rfl K
  | _, _, _, .pair _ t u, rfl, _, _, K => by
    show steps (cost t + cost u + 3 + 1) _ = _
    rw [steps_add, steps_node2 rfl (steps_evalM t rfl) (steps_evalM u rfl) rfl K]; rfl
  | _, _, _, .seq _ t u, rfl, _, _, K => by
    show steps (cost t + cost u + 3 + 1) _ = _
    rw [steps_add, steps_node2 rfl (steps_evalM t rfl) (steps_evalM u rfl) rfl K]; rfl
  | _, _, _, .letUnit _ t u, rfl, _, _, K => by
    show steps (cost t + cost u + 3 + 1) _ = _
    rw [steps_add, steps_node2 rfl (steps_evalM t rfl) (steps_evalM u rfl) rfl K]; rfl
  | _, _, _, .mux _ c t e, rfl, _, _, K => by
    show steps (cost c + cost t + cost e + 4 + 1) _ = _
    rw [steps_add, steps_node3 rfl (steps_evalM c rfl) (steps_evalM t rfl) (steps_evalM e rfl)
      rfl K]; rfl
  | _, _, _, .app (a := A) _ f x, rfl, _, _, K => by
    show steps (cost f + cost x + 4 + ((A.ports false).length + 1)) _ = _
    rw [show ∀ p q l : Nat, p + q + 4 + (l + 1) = p + q + 3 + (l + 2) from by intros; omega,
      steps_add, steps_node2 rfl (steps_evalM f rfl) (steps_evalM x rfl) rfl K,
      Option.bind_some]
    exact steps_build_cut _ _ _ K
  | _, _, _, .letPair (a := A) (b := B) _ M N, rfl, _, _, K => by
    show steps (cost M + cost N + 4 + ((A.ports false ++ B.ports false).length + 1)) _ = _
    rw [show ∀ p q l : Nat, p + q + 4 + (l + 1) = p + q + 3 + (l + 2) from by intros; omega,
      steps_add, steps_node2 rfl (steps_evalM M rfl) (steps_evalM N rfl) rfl K,
      Option.bind_some]
    exact steps_build_cut _ _ _ K
  | _, _, _, .letSeq (a := A) (b := B) _ _ M N₁ N₂, rfl, _, _, K => by
    show steps (cost M + cost N₁ + cost N₂ + 5 + ((A.ports false ++ B.ports false).length + 1))
      _ = _
    rw [show ∀ p q r l : Nat, p + q + r + 5 + (l + 1) = p + q + r + 4 + (l + 2) from by
        intros; omega,
      steps_add, steps_node3 rfl (steps_evalM M rfl) (steps_evalM N₁ rfl) (steps_evalM N₂ rfl)
      rfl K, Option.bind_some]
    exact steps_build_cut _ _ _ K

/-- **Termination with the tex cost.** Evaluating `D` on any stack returns `compile D` to that
same stack after exactly `cost D` steps. -/
theorem steps_eval {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (K : Stack Γ₀ a₀ Γ a) :
    steps (cost t) (.eval t K) = some (.ret (compile t) K) :=
  steps_evalM t rfl K

/-- **The machine computes `compile`.** From `⟨eval D, []⟩` the machine reaches the final
configuration `⟨ret (compile D), []⟩` in exactly `cost D` steps, and stops there. -/
theorem run_eq_compile {Γ : Ctx} {a : Ty} (t : Term .q Γ a) :
    steps (cost t) (init t) = some (.ret (compile t) .top) ∧
      step (Config.ret (compile t) (Stack.top (Γ₀ := Γ) (a₀ := a))) = none :=
  ⟨steps_eval t .top, rfl⟩

theorem run_succ_of_step {c c' : Config Γ₀ a₀} (n : Nat) (h : step c = some c') :
    run (n + 1) c = run n c' := by
  simp [run, h]

theorem run_of_steps : (n : Nat) → {c c' : Config Γ₀ a₀} → steps n c = some c' →
    ∀ m, run (n + m) c = run m c'
  | 0, c, c', h, m => by
    simp only [steps, Option.some.injEq] at h; subst h; simp
  | n + 1, c, c', h, m => by
    rw [steps_succ] at h
    cases hs : step c with
    | none => rw [hs] at h; simp at h
    | some c₁ =>
      rw [hs, Option.bind_some] at h
      rw [show n + 1 + m = (n + m) + 1 by omega, run_succ_of_step _ hs]
      exact run_of_steps n h m

/-- With fuel at least `cost D`, the fuelled runner returns the final configuration. -/
theorem run_init {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (fuel : Nat) (h : cost t ≤ fuel) :
    run fuel (init t) = .ret (compile t) .top := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
  unfold init
  rw [run_of_steps _ (steps_eval t .top) m]
  cases m <;> rfl

/-- Configurations reachable from the initial configuration of `D`. -/
def Reachable {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (c : Config Γ a) : Prop :=
  ∃ k, steps k (init t) = some c

theorem steps_none_of_final : (n : Nat) → (c : Config Γ₀ a₀) → c.IsFinal →
    steps (n + 1) c = none
  | n, c, h => by rw [steps_succ, (progress c).2 h]; rfl

/-- **Termination.** Every configuration reachable from `⟨eval D, []⟩` reaches the unique final
configuration `⟨ret (compile D), []⟩` in finitely many steps. -/
theorem terminates {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (c : Config Γ a) (hc : Reachable t c) :
    ∃ n, steps n c = some (.ret (compile t) .top) := by
  obtain ⟨k, hk⟩ := hc
  unfold init at hk
  by_cases hle : k ≤ cost t
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le hle
    refine ⟨n, ?_⟩
    have := steps_eval t .top
    rw [hn, steps_add, hk, Option.bind_some] at this
    exact this
  · obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_lt (Nat.lt_of_not_le hle)
    have h1 := steps_eval t .top
    have h2 : steps k (Config.eval t .top) = none := by
      rw [hn, show cost t + n + 1 = cost t + (n + 1) by omega, steps_add]
      show (steps (cost t) (Config.eval t .top)).bind (steps (n + 1)) = none
      rw [h1, Option.bind_some]
      exact steps_none_of_final n _ trivial
    rw [h2] at hk; exact absurd hk (by simp)

end Machine

end Qif
