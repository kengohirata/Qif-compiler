import QifProof.Machine.Spec

/-!
# The stack machine runs exactly the big-step derivations (`docs/operational-semantics.tex` §4.3)

* `State.step` is a function: every configuration has **at most one** successor
  (`step_deterministic`), and it has none **exactly** on final states `ans(a) | ε`
  (`step_eq_none_iff`) — progress.
* `runs_reaches`: a big-step run `Runs p a` is realised by the machine from any stack.
* `exec_of_runs` / `exec_eq_of_runs`: the fuel-bounded executor answers `a` for every large
  enough budget, and whenever it answers at all, it answers `a`.
-/

namespace Qif

namespace State

/-- **Determinism**: the transition relation is the graph of a function. -/
theorem step_deterministic {γ : Type} {s s₁ s₂ : State γ} (h₁ : s.step = some s₁)
    (h₂ : s.step = some s₂) : s₁ = s₂ := by
  rw [h₁] at h₂; exact Option.some.inj h₂

/-- **Progress**: a state has no successor iff it is final. -/
theorem step_eq_none_iff {γ : Type} (s : State γ) : s.step = none ↔ ∃ a, s = .ans a .nil := by
  constructor
  · intro h
    match s, h with
    | .run (.ret _) _, h => simp [State.step] at h
    | .run (.call _ _) _, h => simp [State.step] at h
    | .ans _ (.frame _ _), h => simp [State.step] at h
    | .ans a .nil, _ => exact ⟨a, rfl⟩
  · rintro ⟨a, rfl⟩; rfl

theorem result_eq_some {γ : Type} {s : State γ} {a : γ} (h : s.result = some a) :
    s = .ans a .nil := by
  match s, h with
  | .ans b .nil, h => cases h; rfl

theorem runFuel_final {γ : Type} {s : State γ} (h : s.step = none) : ∀ n, runFuel n s = s
  | 0 => rfl
  | n + 1 => by simp [runFuel, h]

theorem runFuel_ans_nil {γ : Type} (a : γ) (n : Nat) : runFuel n (.ans a .nil) = .ans a .nil :=
  runFuel_final rfl n

theorem runFuel_add {γ : Type} : (n m : Nat) → (s : State γ) →
    runFuel (n + m) s = runFuel m (runFuel n s)
  | 0, m, s => by simp [runFuel]
  | n + 1, m, s => by
    rw [Nat.add_right_comm]
    simp only [runFuel]
    cases h : s.step with
    | none => simp [runFuel_final h]
    | some s' => exact runFuel_add n m s'

end State

/-- **Big-step runs are machine runs**: from any stack `K`, `⟨p | K⟩` reaches `ans(a) | K`. -/
theorem runs_reaches : ∀ {α : Type} {p : Prog α} {a : α}, Runs p a →
    ∀ {γ : Type} (K : Stack α γ), ∃ n, State.runFuel n (.run p K) = .ans a K := by
  intro α p a h
  induction h with
  | ret a => intro γ K; exact ⟨1, rfl⟩
  | call c k r a _ _ ih₁ ih₂ =>
    intro γ K
    obtain ⟨n₁, h₁⟩ := ih₁ (.frame k K)
    obtain ⟨n₂, h₂⟩ := ih₂ K
    refine ⟨1 + (n₁ + (1 + n₂)), ?_⟩
    rw [State.runFuel_add, State.runFuel_add, State.runFuel_add]
    show State.runFuel n₂ (State.runFuel 1
      (State.runFuel n₁ (State.runFuel 1 (.run (.call c k) K)))) = _
    have e₁ : State.runFuel 1 (.run (.call c k) K) = .run c.rule (.frame k K) := rfl
    rw [e₁, h₁]
    have e₂ : State.runFuel 1 (.ans r (.frame k K)) = .run (k r) K := rfl
    rw [e₂, h₂]

/-- **Termination of the executor**: a run is found by every large enough budget. -/
theorem exec_of_runs {γ : Type} {p : Prog γ} {a : γ} (h : Runs p a) :
    ∃ N, ∀ fuel, N ≤ fuel → p.exec fuel = some a := by
  obtain ⟨N, hN⟩ := runs_reaches h .nil
  refine ⟨N, fun fuel hf => ?_⟩
  unfold Prog.exec
  rw [show fuel = N + (fuel - N) by omega, State.runFuel_add, hN, State.runFuel_ans_nil]
  rfl

/-- **Uniqueness of answers**: whenever the executor answers, it answers the run's result. -/
theorem exec_eq_of_runs {γ : Type} {p : Prog γ} {a b : γ} (h : Runs p a) {fuel : Nat}
    (hb : p.exec fuel = some b) : b = a := by
  obtain ⟨N, hN⟩ := runs_reaches h .nil
  have hs := State.result_eq_some hb
  rcases Nat.le_total fuel N with hle | hle
  · have := State.runFuel_add fuel (N - fuel) (.run p .nil)
    rw [show fuel + (N - fuel) = N by omega, hN, hs, State.runFuel_ans_nil] at this
    cases this; rfl
  · have := State.runFuel_add N (fuel - N) (.run p .nil)
    rw [show N + (fuel - N) = fuel by omega, hN, hs, State.runFuel_ans_nil] at this
    cases this; rfl

/-- Runs are unique (the rules are deterministic). -/
theorem Runs.unique {γ : Type} {p : Prog γ} {a b : γ} (ha : Runs p a) (hb : Runs p b) : a = b := by
  obtain ⟨N, hN⟩ := exec_of_runs hb
  exact (exec_eq_of_runs ha (hN N (Nat.le_refl N))).symm

end Qif
