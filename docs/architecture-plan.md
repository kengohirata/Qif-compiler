# Qif Architecture

This document summarizes the architecture of the Lean 4 compiler, simulator, and formal proof suite in `qif-lean`. It reflects the complete implementation across finite higher-order compilation (`docs/seq-progress.tex`) and measured `while` loops on the SWAP clock (`docs/while-progress.tex`).

## Authoritative Specifications

| Document | Scope |
| --- | --- |
| [`docs/operational-semantics.pdf`](operational-semantics.pdf) ([LaTeX](operational-semantics.tex)) | Formal small-step operational semantics (BNF grammars, Gentzen inference rules, worked traces, and Lean cross-references) for all four systems: source QC SOS, coherent controlled-context SOS, first-order CEK machine, and online SWAP-clock. |
| [`docs/seq-progress.pdf`](seq-progress.pdf) ([LaTeX](seq-progress.tex), [Japanese summary](operational-semantics.ja.md)) | Finite normalization with side outputs: signed widths, `Val`/`Plan` invariants, `bind`, `split`, unrestricted `assocR`/`expose`, `quote`/`read`, logical relation for termination, stack machine, witness tensors. |
| [`docs/while-progress.pdf`](while-progress.pdf) ([LaTeX](while-progress.tex), [Japanese summary](while-progress.ja.md)) | Measured `while` under coherent control: graded CP fixpoint semantics, finite templates with call slots, one-hot position register, `wait_j^g` SWAPs, round sweeps, single-bit `p₀` measurement, and adequacy. |
| [`python/check_while_clock.py`](../python/check_while_clock.py), `python/check_marker_saturation.py` | Independent Python cross-checks for the `while` clock benchmarks. |

*(Older exploratory drafts in `docs/*.tex` record earlier approaches and are superseded by the two papers above.)*

---

## 1. Design Principles

- **Toolchain & zero external dependencies.** Qif targets Lean `v4.36.0` (pinned in `lean-toolchain`) using only Lean's standard library. `lakefile.toml` builds four default targets: `Qif`, `QifProof`, `smoke` (`Main.lean`), and `qifc` (`Cli.lean`).
- **Forward-only compilation.** Neither `Circ` (`Qif/Machine/Circ.lean`) nor `Circuit` (`Qif/Circuit/Basic.lean`) has an adjoint or inverse constructor. Gates (`Gate` in `Qif/Circuit/Gate.lean`) are uninterpreted symbols (`x`, `y`, `z`, `h`, `s`, `sdg`, `t`, `tdg`, `cx`, `cz`, `swap`, `ccx`, plus opaque loop slots `call i k`); `sdg` and `tdg` are ordinary basis symbols, never synthesized from `s` or `t`.
- **Interpretation-parametric core.** The stack machine and finite semantic preservation theorems quantify over an arbitrary `[GateInterp K]` over any `[Scalar K]`. Only syntactic dilation, CPM adequacy, and flat lowering fix the Clifford+T gate matrices (`[CliffordT K]`).
- **Exact scalars.** Both the executable simulator and kernel-checked benchmarks compute in $\mathbb{Q}(\zeta_8) = \mathbb{Q}(\sqrt{2}, i)$ (`QOmega` in `Qif/Algebra/QOmega.lean`), avoiding floating-point arithmetic in the verified path.
- **Strict axiom audit.** `QifProof/Audit.lean` runs `#print axioms` under `#guard_msgs` on every main theorem and kernel-checked benchmark, ensuring `lake build` fails if `sorry`, a custom `axiom`, or `native_decide` (`Lean.ofReduceBool`) is introduced.

---

## 2. Finite Higher-Order Compiler (`Qif/`)

### 2.1 Frontend & Intrinsically Typed AST

- **Frontend (`Qif/Frontend/`):** `Lexer.lean` decodes UTF-8 byte arrays directly into Unicode code points for fast kernel evaluation; `Parser.lean` runs fuelled recursive descent; `Elab.lean` performs bidirectional type inference, linear usage checking, branch-resource agreement, mode enforcement (`Q` vs. `C`), and dialect selection (`new`, `lics`, `qcqc`), producing `Program`.
- **Syntax (`Qif/Syntax.lean`):** `Term m Γ a` encodes well-typed derivations in mode `m ∈ {.q, .c}`. Context splits (`Split`) and permutations (`Exchange`) are stored explicitly as `Type`-valued data, preserving variable order and multiplicity.

### 2.2 Syntactic Dilation & Simplification

- **Dilation (`Qif/Dilate.lean`):** `dilate : Term .c Γ a → Dilated Γ a` translates `C`-mode derivations into `Q`-mode terms over `Γ♯ ++ env nIn nOut`, where `Ty.eraseBit` replaces `Bool` by `Q`, `α`s are environment inputs prepared in $|1\rangle$, and `ζ : Q ⊸ I` are environment sinks traced out at the end. Measurements copy into a sink via `CX` (`measBody`), classical `if` awaits a `mux` and discards its control bit into a sink while padding unbalanced arms (`cifBody` / `drain`), and each `glob` instantiation receives fresh positional environment wires.
- **Simplification (`Qif/Simplify.lean`):** An optional bottom-up pass (up to 8 passes within a node `budget`) pushes applications into `mux` (`R1`) and performs linear $\beta$-reduction (`R2`, `R3`) via positional substitution `substAt`. Every rewrite preserves semantics (`QifProof/Semantics/Simplify.lean`), and exceeding the budget falls back to the unsimplified subtree.

### 2.3 Preparation, Side-Output Stack Machine, and Lowering

- **Preparation (`Qif/Machine/Prep.lean`):** `Term.prep` eliminates `inj k K` nodes by threading $p = w(A) - w(\Gamma)$ fresh zero-initialized `Q` variables (`t.zctx`), yielding an injection-free, balanced derivation ($w(\Gamma) = w(A)$).
- **Side-output data (`Qif/Machine/Data.lean`):** `Val A n e` and `Plan A n e` track `n` input wires and `e` side outputs owed to the context, maintaining $n - e = w(A)$ (`n + A.neg = A.pos + e`). Quotations (`Val.quote`, `Env.quote`) turn negative ports of open variables—including `Q ⊸ I` sinks—into ordinary side outputs.
- **Deterministic stack and CEK machines (`Qif/Machine/{Circ,Rules,Stack,CEK}.lean`):** `Cmd.rule` dispatches the six commands (`eval`, `ap`, `bind`, `invoke`, `split`, `read`) into continuation-passing `Prog` terms executed by `State.step`. `CEK.lean` defunctionalizes all continuations into explicit first-order (`Type 0`) frames `CEKFrame` and an inductive small-step relation `CEKStep`. The root program `normalize` evaluates the prepared derivation under `Env.quote` and reads the resulting `Plan` into a forward `Circ (normWidth t)`.
- **Boundary arrangement & lowering (`Qif/Compiler.lean`, `Qif/Circuit/Lower.lean`):** `compileQ` wraps `normalizeExec` and `arrange` into `Compiled` (`Circ (cwidth Γ a z)` on `Γ⁺ a⁻ Z → Γ⁻ a⁺`), while `pipeline` produces `CompiledProgram`. `Qif.lower` flattens `Circuit` into multi-controlled `FlatGate` lists (`FlatCircuit`), turning `id`, `regroup`, and `bswap` into zero-gate relabellings and resolving unequal `mux` arm layouts with controlled `fixup` SWAPs.

---

## 3. Unbounded `while` & the SWAP Clock (`Qif/While/`)

- **Loop rule & slot numbering (`Qif/Syntax.lean`, `Qif/While/Template.lean`):** `Term.cwhile` checks `Γ; x : X ⊢_C S : Bool ⊗ X` for first-order `X` (`slotShape X` ensures $X^\sharp$ regroups to `qreg |X♯|`). `Term.renum` assigns distinct preorder slot IDs to outermost loops; a `let f = F in ...` binding creates one logical slot even when used in both arms of a `qif`.
- **Template compilation (`Qif/While/Template.lean`):** `stepTerm` builds `λx. let (b, y) = S[x] in cif b then next(y) else y` with `next` at slot `0` and nested loops at `1 … m`. `compileStep` and `compileWhile` run the finite pipeline and `lower` on the root and every loop body (with slots represented as `Gate.call i k`), appending `homeFixup` so loop states return to their starting local qubits.
- **Lazy unfolding & SWAP clock (`Qif/While/Clock.lean`):**
  - `initial` produces $L_0$, turning root slots into frontier waits (`site ≥ 1`).
  - `extend` produces $L_{n+1}$ from $L_n$: `frontierAddrs` collects distinct logical call addresses `addr` in lexicographic order; `allocate` assigns one fresh data-qubit environment block per logical address; `rewrite` expands each frontier `wait_j^g{a}` in place into `wait_j^g` followed by `guard_g(body(a))` with fresh wait sites.
  - `sweep` maps each data gate `G^g` to `G` controlled on `p₀ = 1 ∧ g`, and each `wait_j^g` to `SWAP(p₀, p_j)` controlled on `g` alone (using physical qubit numbering `dq q = 2q` and `pq j = 2j + 1`).
- **Execution, emission, and simulation (`Qif/While/{Sim,Emit}.lean`):** `Emit.qasm3` emits adaptive OpenQASM 3.0 guarded by `halt_r = measure p[0];` and `if (halted == 0) { ... }`; `CSim` simulates rounds $0 \dots R$ exactly in $\mathbb{Q}(\zeta_8)$ over compressed `(pos, bits)` sparse vectors.

---

## 4. Verification Architecture (`QifProof/`)

| Directory / File | Main Theorems & Role |
| --- | --- |
| `QifProof/Algebra/`, `Linear/` | Ring & positivity laws for `QOmega`; finite-dimensional matrix algebra `Mat K xs ys`; unitarity of `mul`, `kron`, `mux`, `dsum`. |
| `QifProof/Circuit/` | Standard `GateInterp`; `Circuit.denote_unitary`, `denote_ctrl`; `muxGate` phase-exactness; `lower_run`, `lower_denote_eq`. |
| `QifProof/Semantics/` | Pure tensor semantics (`sem`), CPM semantics (`cpm`), `sem_simplify`, and `cpm_eq_dilate`. |
| `QifProof/Machine/` | `Witness`, `Cmd.sound`, `normalize_runs` (via logical relation `GoodV`), `State.step_deterministic`, `CEK` (`cekStep_deterministic`, `cek_progress`, `cek_terminates_and_agrees`), `sem_prep`, `Compiled.lower_ok`, `compileQ_total`, `compileQ_unique`, `compileQ_sem`, `pipeline_adequate`, `pipeline_lower_adequate`, `compileQ_gates`, `pipeline_gates`. |
| `QifProof/OpSem/` | `QuantumClassical` (`qc_subject_reduction`, `qc_decompose_exists`, `qc_decompose_unique`, `qc_progress`, `qc_graded_adequacy`, `qc_online_clock_adequacy`), `ControlledTerm` (`ctrlStep_preserves_typing`, `ctrlStep_sound`, `ctrlStar_sound`, `switchOpSem_agrees_with_compileQ`), and `WhileClock` (`onlineInit_wf`, `online_deterministic`, `onlineStep_preserves_wf`, `online_round_reaches_test`, `online_progress`, `online_unfold_reachable`). |
| `QifProof/Sim.lean` | `Sim.run_spec`, `Sim.apply_eq_denote` (sparse simulator equals matrix denotation). |
| `QifProof/While/GradedLoop.lean` | `whileLoop_fixpoint`, `whileLoop_unique`, `telescoping_eq`, `telescoping_le`. |
| `QifProof/While/Clock.lean` | `ctrlGate_unitary`, `waitGate_unitary`, `applyList_preserves_oneHot`, `swapClock_recurrence`, `roundReturned_eq_transferPoly`. |
| `QifProof/While/Unfold.lean` | `earliest_arrival`, `unfolding_preservation`. |
| `QifProof/While/Progress.lean` | `measurement_completeness`, `trace_haltReturn_add_contState`, `detStep_deterministic`, `while_operational_progress`, `zero_halting_still_progresses`. |
| `QifProof/While/Adequacy.lean` | `marked_dilation_channel`, `loopChain_roundChannel_eq_whileLoop`, `returnLe_eq_gradedSum`, `returnInf_leastFixpoint`. |
| `QifProof/While/Bridge.lean` | `unfold_sites_bound`, `unfold_sites_nodup`, `unfoldToClockInstrs_marked_dilation`, `compileStep_pipeline`, `compileWhile_root_pipeline`. |
| `QifProof/Test/` | Kernel-checked tests: `Switch`, `SwitchAdequacy`, `Lower`, `Regression`, `SeqProgress`, `Frontend`, `While`, `WhileClock`. |
| `QifProof/Audit.lean` | `#print axioms` under `#guard_msgs` verifying `[propext, Classical.choice, Quot.sound]` only. |

**Verification scope for `while`.** The graded fixpoint semantics, clock algebra, unfolding preservation, operational progress, marked dilation, executable bridge, and constant-step first-order loop-chain adequacy are proved in Lean (`QifProof/While/`), alongside kernel-checked round-8 executions (`WhileClock.lean`, `Test/While.lean`). General adequacy $\operatorname{Return}_{\le n}(M) = \sum_{k=0}^n C_{M,k}$ for arbitrary nested higher-order programs is established in [`docs/while-progress.pdf`](while-progress.pdf).

---

## 5. Module Map

| Path | Role |
| --- | --- |
| `Qif/Syntax.lean`, `Qif/Dilate.lean`, `Qif/Simplify.lean` | Typed Q/C derivations, dilation, simplification |
| `Qif/Frontend/` (`AST`, `Lexer`, `Parser`, `Elab`, `Print`) | Surface syntax parser and bidirectional linear elaborator |
| `Qif/Circuit/` (`Gate`, `Ports`, `Route`, `Basic`, `Lower`) | Forward gates, structured circuits, flat lowering |
| `Qif/Machine/` (`Circ`, `Prep`, `Data`, `Rules`, `Stack`, `CEK`) | Preparation, side-output machine, first-order CEK machine, forward instruction IR |
| `Qif/OpSem/` (`QuantumClassical`, `ControlledTerm`, `WhileClock`) | Source QC SOS, coherent controlled-context SOS, syntactic online SWAP-clock |
| `Qif/Compiler.lean`, `Qif/Channel.lean`, `Qif/ParamNames.lean` | `compileQ`, `pipeline`, `CompiledProgram`, channel/Choi extraction |
| `Qif/While/` (`Template`, `Clock`, `Sim`, `Emit`) | Loop templates, lazy unfolding, SWAP clock, simulator, OpenQASM/diagrams |
| `Qif/{Qasm,Viz,Sim,Simulate}.lean` | OpenQASM 2/3, ASCII/SVG diagrams, exact $\mathbb{Q}(\zeta_8)$ simulator |
| `Cli.lean`, `Main.lean` | `qifc` CLI driver and `smoke` test binary |
| `QifProof/**` | Formal proofs, kernel benchmarks, and `Audit.lean` |
