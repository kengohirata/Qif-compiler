import Qif.Machine.Rules

/-!
# The deterministic stack machine (`docs/operational-semantics.tex` §4.2, `docs/manual.md` §4)

A state is either a running rule body `⟨p | K⟩` or an answer `ans(a)` returned to the stack `K`.
A stack frame `k` holds the rest of a rule body: the queue of remaining subcalls and the
assembly, with the replies received so far captured in `k`.  The three transitions are

* `⟨ret a | K⟩ → ans(a) | K`                       (assembly done),
* `⟨call c k | K⟩ → ⟨rule(c) | k :: K⟩`            (dispatch the next subcall, push the frame),
* `ans(b) | k :: K → ⟨k b | K⟩`                    (return the reply into the frame).

A final state is `ans(C)` at the empty stack.  `State.step` is a function, so every reachable
configuration has at most one successor; it is `none` exactly on final states (`Qif.step_none`,
`QifProof/Machine/Stack.lean`).

`normalize t` is the root command: thread the preparation variables (`Term.prep`), quote the
context, evaluate, then read the resulting plan.  Its output is a first-order list on
`Γ⁺ Z A⁻ → A⁺ Γ⁻` (`Z` the zero-initialised preparation inputs).
-/

namespace Qif

/-- Stacks of frames; `Stack α γ` expects a reply of type `α` and finally yields a `γ`. -/
inductive Stack : Type → Type → Type 1 where
  | nil {γ : Type} : Stack γ γ
  | frame {α β γ : Type} (k : α → Prog β) (K : Stack β γ) : Stack α γ

/-- Machine states with final answer type `γ`. -/
inductive State (γ : Type) : Type 1 where
  | run {α : Type} (p : Prog α) (K : Stack α γ) : State γ
  | ans {α : Type} (a : α) (K : Stack α γ) : State γ

namespace State

/-- **One step** of the machine (`none` on final states). -/
def step {γ : Type} : State γ → Option (State γ)
  | .run (.ret a) K => some (.ans a K)
  | .run (.call c k) K => some (.run c.rule (.frame k K))
  | .ans a (.frame k K) => some (.run (k a) K)
  | .ans _ .nil => none

/-- The answer of a final state. -/
def result {γ : Type} : State γ → Option γ
  | .ans a .nil => some a
  | _ => none

/-- Run for at most `fuel` steps. -/
def runFuel {γ : Type} : Nat → State γ → State γ
  | 0, s => s
  | fuel + 1, s =>
    match s.step with
    | none => s
    | some s' => runFuel fuel s'

end State

/-- Run a program on the machine from the empty stack. -/
def Prog.exec {γ : Type} (fuel : Nat) (p : Prog γ) : Option γ :=
  (State.runFuel fuel (.run p .nil)).result

/-- Number of steps taken (for statistics). -/
def Prog.steps {γ : Type} (fuel : Nat) (p : Prog γ) : Nat :=
  go fuel (.run p .nil) 0
where
  go : Nat → State γ → Nat → Nat
    | 0, _, acc => acc
    | fuel + 1, s, acc =>
      match s.step with
      | none => acc
      | some s' => go fuel s' (acc + 1)

/-- Width of the normal output of `Γ ⊢ t : A`: `Γ⁺ + |Z| + A⁻`. -/
abbrev normWidth {Γ : Ctx} {A : Ty} (t : Term .q Γ A) : Nat :=
  ctxCnt true (Γ ++ t.zctx) + A.neg

/-- **The root command.**  Thread the preparation variables, quote the context, evaluate the
balanced term, then read the resulting plan. -/
def normalize {Γ : Ctx} {A : Ty} (t : Term .q Γ A) : Prog (Circ (normWidth t)) :=
  .call (.eval t.prep t.injFree_prep (Env.quote (Γ ++ t.zctx))) fun T =>
  .call (.read T) fun D => .ret D

/-- Default step budget of the executable compiler. -/
def defaultFuel : Nat := 100000000

/-- Normalise on the machine (`none` only if the step budget is exhausted, which the
termination theorem rules out for a large enough budget). -/
def normalizeExec {Γ : Ctx} {A : Ty} (t : Term .q Γ A) (fuel : Nat := defaultFuel) :
    Option (Circ (normWidth t)) :=
  (normalize t).exec fuel

end Qif
