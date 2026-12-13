# Qif Lean — Architecture Plan, v2

Status: 2026-12-13 · Phases 1, 2 and 3 implemented and verified (`lake build`, 218 jobs).

This is the normative blueprint of the verified Qif compiler. It replaces the v1 plan, whose
closure-ancilla construction (negative ports closed by `U†`) has been retired: the v2 compiler
never builds an adjoint, never reads a gate matrix and allocates no closure ancillas.

The authoritative specifications are the author's research notes, which are not edited by
implementation work:

| Note | Role |
|---|---|
| `docs/seq-progress.tex` (`.pdf`) | **Phase 1.** Finite normalisation with side outputs: values and plans, `bind`, `split`, both associations, `expose`/`await`, `quote`/`read`, the logical relation, the stack machine, witness tensors, worked traces (pp. 15–17). |
| `docs/operational-semantics.ja.md` | Reading guide to `seq-progress.tex` (in Japanese). |
| `docs/while-progress.tex` (`.pdf`), `docs/while-progress.ja.md` | **Phases 2–3.** Measured `while` by forward circuit generation: slots, templates, `wait_j^g`, the one-hot position register, sweeps and the binary test. |
| `python/check_while_clock.py`, `python/check_marker_saturation.py` | Independent finite checks for Phase 2–3 examples. |
| `docs/seq-rewriting.tex`, `docs/forward-closure.tex`, `docs/forward-machine.tex`, `docs/cpm-while.tex`, `docs/incremental-dilation.tex`, `docs/arbitrary-unitaries.tex`, `docs/qif-machine.tex` | Earlier proposals and background; not normative for v2. |

---

## Contents

1. Global rules
2. What changed from v1
3. Phase 1: the finite dagger-free compiler (implemented)
4. Phase 1: proof architecture and headline theorems (implemented)
5. Phase 1: tests, audit, executables (implemented)
6. Phase 2: finite templates with named slots and `wait_j^g` (implemented)
7. Phase 3: the sweep machine for measured `while` (implemented)
8. Module map
9. Risk register

---

## 1. Global rules

* **Toolchain.** Lean 4.36.0, Lake package `qif`; default targets `Qif`, `QifProof`, `smoke`
  (`Main.lean`), `qifc` (`Cli.lean`). `lake clean && lake build` must finish with 0 errors and
  0 warnings.
* **Proof rigour.** No `sorry`, no custom `axiom`, no `native_decide` (`decide` and
  `decide +kernel` only). Every headline theorem and kernel-checked test is listed in
  `QifProof/Audit.lean`, which `#print axioms` each one; the allowed set is exactly
  `[propext, Classical.choice, Quot.sound]`.
* **Forward gates only.** Gates are named symbols `x y z h s sdg t tdg cx cz swap ccx` (plus
  opaque call slots `call i k` for `while` templates, `Qif/Circuit/Gate.lean`). `sdg`/`tdg` are
  ordinary members of the alphabet; no pass produces them from `s`/`t`. No IR has an
  adjoint/inverse constructor, and no pass inspects a gate matrix.
* **Interpretation-parametric proofs.** The machine, the compiler and all semantic theorems are
  stated for an arbitrary `[GateInterp K]` (any matrices for the gate symbols). Only the CPM layer
  (dilation of measurements and constants) and flat lowering use the standard Clifford+T
  interpretation `GateInterp.std` (`[CliffordT K]`).
* **Exact scalars.** `ℚ(ζ₈)` (`Qif/Algebra/QOmega.lean`) for the simulator and kernel-checked
  numerical tests.

## 2. What changed from v1

| v1 | v2 |
|---|---|
| `Circuit.adjoint`, `closeFirst`/`closeAll`, negative-port closure by `U†` on borrowed qubits | Removed. `Circuit` and the machine IR `Circ` are forward-only. |
| Work registers `r`, `s` and the closure macro | Removed. The only extra wires are the `z` zero-initialised preparation qubits introduced by register injections (`inj`) and constant kets. |
| Machine restricted to first-order cuts for unconditional proofs | The seq-progress machine normalises **every** well-typed Q derivation, including higher-order open terms, unrestricted `assocR` and `expose`. |
| `QifProof/Causal/*`, `QifProof/Compile/*` (conditional closure legality) | Replaced by `QifProof/Machine/*`: unconditional witness-tensor soundness and a logical-relation termination proof. |
| No measured iteration in `Qif/` | C-mode `while x => S` (`X` first-order) compiled to finite templates (`Qif/While/Template.lean`) and executed on the SWAP clock (`Qif/While/{Clock,Sim,Emit}.lean`), verified in `QifProof/While/*` and `QifProof/Test/While.lean`. |

## 3. Phase 1: the finite dagger-free compiler

### 3.1 Source

`Qif/Syntax.lean`. Types `one | bit | qreg k | tensor | seq (◁) | arr (⊸)` with `Q = qreg 1`.
Two modes: Q (pure, linear, the BV structure `seq/letSeq/awaitQ/expose/assocL/assocR/interch`,
coherent choice `mux`, gates, injections `inj k K`, regroupings `cast`) and C (adds measurement,
classical `cif`, basis constants, globals, `while`, and `embed` of Q). Derivations are
intrinsically typed (`Term m Γ a`, contexts split by `Split` evidence).

**Signed ports.** `Ty.pos`/`Ty.neg` count positive/negative qubit ports
(`arr A B`: `pos = A.neg + B.pos`, `neg = A.pos + B.neg`); the signed width is
`w(A) = pos − neg`, so `w(Q ⊸ Q) = 0` and `w(Q ⊸ (Q ⊸ Q)) = −1`.

### 3.2 Preparation (`Qif/Machine/Prep.lean`, notes p. 2)

`Term.prep t : Term .q (Γ ++ t.zctx) A` replaces every injection by a closure over fresh qubit
variables `t.zctx` (all of type `Q`, shared between the two arms of a choice). The result is
injection-free and **balanced** (`Term.balanced`: `w(Γ ++ zctx) = w(A)`), which is what the
width invariant of the machine needs. `Term.zctx_length` gives `Γ⁺ + A⁻ + z = Γ⁻ + A⁺`.

### 3.3 Machine data (`Qif/Machine/Data.lean`, notes pp. 3–4, 9)

Mutual inductive families, all intrinsically typed with Forded `Nat` indices:

* `Val A n e` — values with `n` input wires and `e` **side outputs** (wires owed to the context):
  `unit`, `bitw`, `wire k`, `pair`, sequence values `seqv L R` (`⟨L | R⟩`), source closures
  `lam t h ρ`, primitive gates `prim g`, regroupings `castv`, exposed closures `exposed` (`h_f`),
  formal quote closures `formal A B`.
* `Plan A n e` — `ret v`, `pre P T`, `post T P`, `keep k T`, `case T₀ T₁` (control is the last
  input and is passed to the last side output).
* `Env Γ n e` — environments.

Width equation (1): `n = w(A) + e` (`Val.inv`, `Plan.inv`). The split middle width is
`mid A n = n + A.neg − A.pos` (`mid_eq` proves `m = n − w(A) = e + w(B)`).
`Val.quote A : Val A A.pos A.neg`, `Env.quote Γ` quote open variables (p. 9).
`Env.split`/`Env.exch` realise context splits/exchanges by forward relabellings `πi`, `πo`.

### 3.4 Forward IR (`Qif/Machine/Circ.lean`)

`Circ k` on `k` qubits: `id`, `gate g`, `swap a b` (block relabelling), `seq`, `par`,
`ctrl c₀ c₁` (coherent choice on the last wire; `c₀` under `|0⟩`, `c₁` under `|1⟩`).
There is no inverse constructor. `Circ.toCircuit` embeds into the structured `Circuit` IR.

### 3.5 Rules (`Qif/Machine/Rules.lean`, notes pp. 4–9)

Rules are programs `Prog α := ret a | call (c : Cmd) (k : c.Reply → Prog α)` over six commands:

| Command | Reply | Notes |
|---|---|---|
| `eval t h ρ` | `Plan A n e` | evaluation of an injection-free derivation in an environment (§08) |
| `ap f v` | `Plan B (d+n) (r+e)` | application of a function value (lam / prim / castv / exposed / formal) |
| `bind T κ` | `Plan B (n+d) (e+f)` | linear bind (4): descends the plan tree, invokes `κ` only at `ret` leaves |
| `invoke κ v` | `Plan B (n+d) (e+f)` | a client on a value (13 client forms: appArg, appFun, pairL/R, letUnit, letPair, letSeq, await, expose, assocL, assocR, interch, mux) |
| `split T` | `Plan A n m × Plan B m e` | the splitting lemma (5) for `T : Plan (A ◁ B) n e` |
| `read T` | `Circ (n + A.neg)` | reading (11): an instruction list `n + A⁻ → A⁺ + e` |

`Cmd.rule : (c : Cmd) → Prog c.Reply` dispatches. All instruction lists are assembled from
existing gates with `id`, `swap`, `seq`, `par`, `ctrl` only.

### 3.6 Stack machine (`Qif/Machine/Stack.lean`, notes p. 12)

`State γ` is a frame stack; `step` is a deterministic small-step function (dispatch a `call`,
return a reply to the top frame), `runFuel` iterates it, `Prog.exec fuel p : Option γ`.
`normalize t := call (eval t.prep _ (Env.quote (Γ ++ t.zctx))) (fun T => call (read T) ret)`
produces the **normal list** `D : Circ (Γ⁺ + Z + A⁻)` on wires `Γ⁺ Z A⁻ → A⁺ Γ⁻`.

### 3.7 Compiler and back ends

* `Qif/Compiler.lean`: `compileQ fuel t : Except String (Compiled Γ a)` runs the machine;
  `arrange` reorders the normal list to the boundary layout `Γ⁺ a⁻ Z → Γ⁻ a⁺`;
  `Compiled` = {`z`, `list : Circ (cwidth Γ a z)`, `balance`}; `Compiled.circ` is the structured
  circuit `inputs Γ a ++ qs z → outputs Γ a`. `pipeline` (C mode) = `dilate` → optional
  `simplify` → `compileQ`; `pipelineQ` (Q mode).
* `Qif/Circuit/Lower.lean`: `lower : Circuit xs ys → Except String FlatCircuit` — flat qubit
  gate lists with polarity controls `ctrls : List (Nat × Bool)`; block swaps, regroupings and
  parallel composition are free relabellings.
* `Qif/Qasm.lean` (OpenQASM 3.0 / 2.0), `Qif/Viz.lean` (ASCII/SVG), `Qif/Sim.lean` +
  `Qif/Simulate.lean` (exact `ℚ(ζ₈)` simulator), `Qif/Channel.lean` (channel/Choi views),
  `Qif/Frontend/*` (concrete syntax), `Cli.lean` (`qifc`), `Main.lean` (`smoke`).

## 4. Phase 1: proof architecture and headline theorems

### 4.1 Witness tensors (`QifProof/Machine/Witness.lean`, notes pp. 13–14)

`Val.W`, `Plan.W`, `Env.W : List Bool → Asn A → List Bool → K` (inputs, type assignment, side
outputs) and `Client.ker`. Key lemmas: `Plan.W_pre/post/keep/case` (relabelling through
`IsPerm` instruction lists), `seqIntro_W`, `Val.W_quote`/`Env.W_quote` (quotes are Kronecker
deltas), `Env.split_spec`, `Env.exch_spec`.

### 4.2 Specifications and soundness (`QifProof/Machine/Spec.lean`, `Sound*.lean`)

`Cmd.Spec c r` states the witness equation of each command (eval: `T.W = Σ_γ ρ.W · ⟦t⟧`;
ap/bind/invoke: sums over the intermediate assignment; split: the middle bit-sum (5);
read: `D.amp (bits α⁺ ++ o) (i ++ bits α⁻) = T.W i α o`). `Prog.WP` is the weakest
precondition; `Runs p a` is the big-step run relation; `Runs.sound` lifts per-rule proofs to
every run. Per-rule theorems: `evalRule_wp` (`SoundEval`), `apRule_wp` (`SoundAp`),
`bindRule_wp`, `splitRule_wp`, `readRule_wp` (`SoundPlan`), `invokeRule_wp` (`SoundInvoke`).

### 4.3 Termination (`QifProof/Machine/Good.lean`, notes pp. 10–11)

Logical relation `GoodV` by recursion on the type (at `A ⊸ B`: every application to a good
argument runs to a good plan), `PAll` on plan leaves, `EnvGood`, `ClientGood`; the auxiliary
lemmas for binding, splitting and the boundary; the fundamental lemma; and
`normalize_runs t : ∃ D, Runs (normalize t) D` for **every** Q derivation.

### 4.4 Small steps (`QifProof/Machine/Exec.lean`, notes p. 12)

`State.step_deterministic`, `State.step_eq_none_iff` (progress: a state is stuck iff final),
`exec_of_runs` (a run is reached by the executor for all large fuel), `exec_eq_of_runs`,
`Runs.unique`.

### 4.5 Bridges

`PrepSem.lean` (`sem_prep`: the prepared derivation on `|0⟩` preparation inputs has the
original tensor), `Bridge.lean` (bits of context assignments, `arrange_amp`,
`Compiled.circ_denote`), `LowerOk.lean` (`Compiled.lower_ok`: lowering always succeeds),
`QifProof/Circuit/Lower.lean` (`lower_denote`), `QifProof/Semantics/Adequacy.lean`
(`cpm_eq_dilate`), `QifProof/Semantics/Simplify.lean` (`sem_simplify`).

### 4.6 Headline theorems (`QifProof/Machine/Root.lean`, `DaggerFree.lean`)

| Theorem | Statement (informal) |
|---|---|
| `Cmd.rule_wp`, `Cmd.sound` | every rule meets its witness specification |
| `normalize_sound` | the normal list has the amplitudes of the prepared derivation |
| `normalize_correct` | with preparation qubits at `|0⟩`, those of the source derivation |
| `compileQ_total` | the compiler succeeds for every well-typed Q derivation once fuel is large enough |
| `compileQ_unique` | the compiled result does not depend on the fuel |
| `compileQ_sem`, `compileQ_denote` | **semantics preservation** for every Q derivation (incl. higher-order open terms), any gate interpretation |
| `pipelineQ_sem` | the same through optional simplification |
| `pipeline_adequate` | **CPM adequacy** of `dilate → (simplify) → compile` for every C derivation |
| `compileQ_lower`, `pipeline_lower_adequate` | the same through flat lowering, which always succeeds |
| `compileQ_gates`, `pipeline_gates` | **dagger-freeness / gate provenance**: every gate in the compiled list is a gate symbol of the source Q derivation (for the C-mode pipeline: of the dilated, possibly simplified body `art.body`) |
| `normalize_runs`, `State.step_deterministic`, `State.step_eq_none_iff`, `exec_of_runs`, `Runs.unique` | termination, determinism, progress |

Width and split invariants are enforced by the indices of `Val`/`Plan`/`Env` (an ill-typed or
ill-sized machine state cannot be built); `Env.split_spec` and `splitRule_wp` give their meaning.

## 5. Phase 1: tests, audit, executables

* `QifProof/Test/SeqProgress.lean`: Traces I–III of `seq-progress.tex` pp. 15–17 (and the
  instantiated client of Trace II) compiled by the executable compiler; flat circuits checked by
  `decide +kernel`; semantic corollaries from `compileQ_lower` for every Clifford+T scalar type.
* `QifProof/Test/Switch.lean`, `SwitchAdequacy.lean`: SWITCH (`examples/switch.qif`): Choi
  equality, `P(+) = 3/4`, swapped environment order `1/2`.
* `QifProof/Test/Regression.lean`, `Lower.lean`, `Frontend.lean`: regressions, flat lowering,
  frontend positive/negative cases.
* `QifProof/Audit.lean`: `#print axioms` for every headline theorem and test.
* Executables: `lake exe smoke`; `lake exe qifc FILE --emit qasm3|flat|viz|svg|stats|ir|sim`.

## 6. Phase 2: finite templates with named slots and `wait_j^g` (implemented)

Source: `while-progress.tex` pp. 2–6. Implemented in `Qif/Syntax.lean`, `Qif/Frontend/`,
`Qif/Circuit/Gate.lean`, `Qif/Dilate.lean`, and `Qif/While/Template.lean`.

### 6.1 Surface and syntax

* C-only rule `Term.cwhile` (`Qif/Syntax.lean`):
  `Γ; x:X ⊢ S : Bool ⊗ X, X first-order ⟹ Γ; ∅ ⊢ while(x.S) : X ⊸ X`.
* Surface syntax `while x => S` / `while (x : X) => S` (`Qif/Frontend/{Parser,Elab}.lean`), with
  explicit error kinds `WhileInQMode`, `HigherOrderWhile`, and `WhileCapture`.
* `Gate.call (i : Nat) (arity : Nat)` (`Qif/Circuit/Gate.lean`, `QGate.call`) represents an
  unexpanded loop slot in the gate alphabet. Because all Phase 1 semantic theorems quantify over
  arbitrary `[GateInterp K]`, they hold with slot symbols present.

### 6.2 Template extraction and compilation (`Qif/While/Template.lean`)

* `Term.renum`: numbers outermost `cwhile` nodes in preorder `k, k + 1, …` without entering
  loop bodies; a `let f = F in ...` bound once is one logical call even when `f` occurs in both
  arms of a `qif`.
* `stepTerm`: builds the one-step template (4) `λx. let (b, y) = S[x] in cif b then next(y) else y`
  with `next = cwhile 0 S₀` as slot `0` and inner loops as slots `1 … m`.
* `compileStep` / `compileForest` / `compileWhile`: compiles the root and every loop template
  through the finite pipeline `Qif.pipeline` + `Qif.lower` (with `homeFixup` returning the state
  to `nIn … nIn+w-1` and environment sinks to `envPositions`), producing `WProgram` (`RootCode`
  plus `List TCode`).
* `QifProof/While/Bridge.lean` (`compileStep_pipeline`, `compileWhile_root_pipeline`) connects
  `compileStep` and `compileWhile` directly to `Qif.pipeline` and `Qif.lower`.

## 7. Phase 3: the sweep machine for measured `while` (implemented)

Source: `while-progress.tex` pp. 6–16, `while-progress.ja.md` §§2–5. Implemented in
`Qif/While/{Clock,Sim,Emit}.lean` and `Cli.lean`, and verified in `QifProof/While/*` and
`QifProof/Test/While.lean`.

* **Lists `L_n` (rewrite (5), `Qif/While/Clock.lean`).** `initial w` produces `L_0` with slots as
  frontier waits (`sites` from `1`). `extend w L` allocates one environment block per distinct
  logical frontier address in lexicographic order (`frontierAddrs`, `allocate`) and runs
  `rewrite` to replace each frontier `wait_j^g{a}` by `wait_j^g · guard_g(body(a))` with fresh
  wait sites; `unfold w n` iterates `extend`.
* **Execution and simulation (`Qif/While/Clock.lean`, `Qif/While/Sim.lean`).** `sweep L` emits
  rule (8): data gates under `p₀ = 1 ∧ g`, waits as `SWAP(p₀, p_j)` under `g` alone. `CSim.run`
  runs the sparse `ℚ(ζ₈)` simulator round by round, measuring `p₀` (`CSim.test`), preparing
  new `α` blocks (`prepAlphas`), and computing exact halting probabilities, pending mass and
  reduced output states (plus `--measure-sites` for the destructive site-measurement check).
* **CLI (`Cli.lean`, `Qif/While/Emit.lean`).** `qifc --rounds R` emits `qasm3` (adaptive
  OpenQASM 3 with `halt_r = measure p[0];` and `if (halted == 0) { ... }`), `flat`, `viz`, `svg`,
  `stats`, `ir`, and `sim` (`--input SPEC`, `--measure-sites`).
* **Formal verification (`QifProof/While/*`).**
  * `GradedLoop.lean`: graded series `whileLoop B D`, `whileLoop_fixpoint`, `whileLoop_unique`,
    `telescoping_eq`, `telescoping_le`.
  * `Clock.lean`: one-hot subspace `InOneHot`, unitarity (`ctrlGate_unitary`, `waitGate_unitary`),
    `ClockInstr.swapClock_recurrence`, `aAfter_eq_transferPoly`, `roundReturned_eq_transferPoly`.
  * `Unfold.lean`: `UnfoldTree`, `IsExpansion`, `earliest_arrival`, `unfolding_preservation`.
  * `Progress.lean`: `measurement_completeness`, `trace_haltReturn_add_contState`,
    `detStep_deterministic`, `scan_reaches_measureP0`, `while_operational_progress`,
    `zero_halting_still_progresses`.
  * `Adequacy.lean`: `expandTreeAux_isExpansion`, `marked_dilation_channel`,
    `loopChain_roundChannel_eq_whileLoop`, `returnLe_eq_gradedSum`,
    `returnLe_monotone_loewner`, `returnInf_leastFixpoint`.
  * `Bridge.lean`: `unfold_sites_bound`, `unfold_sites_nodup`, `unfoldToClockInstrs_distinctSites`,
    `unfoldToClockInstrs_roundReturned_eq_transferPoly`, `unfoldToClockInstrs_marked_dilation`,
    `compileStep_pipeline`, `compileWhile_root_pipeline`.
  * `CheckWhileClock.lean`: all 4 benchmark families (`switch`, `two`, `nested`, `mixed`)
    kernel-checked through round 8 (`255/256`, `85/128`, `255/512 < 85/128`, etc.).
  * `QifProof/Test/While.lean`: surface-to-clock pipeline (`elabProgram → compileWhile → unfold →
    CSim`) kernel-checked on `while_switch`, `while_coin`, `while_two`, `while_nested`, and
    `examples/bad/while_*.qif`.

## 8. Module map

| Module | Contents |
|---|---|
| `Qif/Syntax.lean`, `Qif/Dilate.lean`, `Qif/Simplify.lean` | source, C→Q dilation, simplifier |
| `Qif/Circuit/{Gate,Basic,Ports,Route,Lower}.lean`, `Qif/Circuit.lean` | forward gates, structured `Circuit`, flat lowering |
| `Qif/Machine/{Circ,Prep,Data,Rules,Stack}.lean` | machine IR, preparation, data, rules, stack machine |
| `Qif/Compiler.lean` | `compileQ`, `arrange`, `Compiled`, `pipeline`, `pipelineQ`, `Program` |
| `Qif/While/{Template,Clock,Sim,Emit}.lean`, `Qif/While.lean` | `while` template compiler, lazy unfolding, SWAP clock, sparse simulator, emitters |
| `Qif/{Qasm,Viz,Sim,Simulate,Channel,ParamNames}.lean`, `Qif/Frontend/*` | back ends and front end |
| `QifProof/Semantics/*` | tensor semantics, CPM, dilation adequacy, simplifier soundness |
| `QifProof/Circuit/*`, `QifProof/Linear/*`, `QifProof/Algebra/*` | circuit semantics and lowering proof |
| `QifProof/Machine/{Bits,Circ,Witness,Spec,Exec,Good,PrepSem}.lean` | machine meta-theory |
| `QifProof/Machine/{SoundEval,SoundAp,SoundPlan,SoundInvoke}.lean` | per-rule soundness |
| `QifProof/Machine/{Bridge,LowerOk,Root,DaggerFree}.lean` | finite headline theorems |
| `QifProof/While/{GradedLoop,Clock,Unfold,Progress,Adequacy,Bridge,CheckWhileClock}.lean` | `while` semantics, clock algebra, unfolding, progress, adequacy, bridge, benchmark checks |
| `QifProof/Test/*`, `QifProof/Audit.lean` | kernel-checked tests (finite + `While.lean`) and the axiom audit |

## 9. Risk register

| Risk | Mitigation |
|---|---|
| Kernel evaluation of the machine in tests becomes slow | tests bundle per-program elaboration/compilation (`observeSwitch`, `observeSimple`, `observeTwo`) and use `decide +kernel`; termination theorem makes fuel only an execution budget |
| Horizon truncation in emitted OpenQASM 3 for `while` | `--rounds R` prints exact horizon and `CSim` prints exact remaining pending mass; `zero_halting_still_progresses` proves unconditional progress |
| Whole-language `while` adequacy beyond constant-step loop chains | clock algebra, unfolding preservation, marked dilation, progress and loop-chain adequacy are proved in Lean (`QifProof/While/`); full-language adequacy is proved on paper in `docs/while-progress.tex` |
| Fuel exhaustion in the executable on large programs | `compileQ` reports an explicit error; `Options.fuel` is configurable |
