# Qif: a verified compiler for higher-order quantum control, measurement and `while`

Qif is a compiler, written and verified in Lean 4, for a quantum programming language that
combines **higher-order coherent control** (the λ_qif calculus of Hirata–Tsukada,
[arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1), LICS 2026) with **measurement,
classical control and unbounded measured iteration** (from the QC-QC arXiv paper *A
Physically-Realisable Quantum Programming Language with Quantum-Controlled Quantum Channels*,
extended with a `while` loop). A program can, for example, bind two measuring channels, build a
superposition of the two orders in which they are composed, apply it, and only then release the
control qubit: the quantum SWITCH. It can also put a *loop that runs for an unbounded, random
number of rounds* under that same coherent control, and the compiled circuit keeps the two
orders interfering across rounds.

The compiler turns such programs into flat qubit circuits and OpenQASM. It never builds an
adjoint: every gate of the output is a gate of the source, written forward. The functions that
run in the executable are the ones proved correct, with exact arithmetic in ℚ(ζ₈) and no floating
point anywhere in the trusted path.

**Documentation:** [English Manual](docs/manual.md) ·
[Japanese manual (manual.ja.md)](docs/manual.ja.md) ·
[architecture plan](docs/architecture-plan.md) ·
[design note](docs/qcqc-qif-design.md)

**Research notes**

- Finite cut elimination with side outputs · [PDF](docs/seq-progress.pdf) · [Japanese summary](docs/operational-semantics.ja.md) · [LaTeX](docs/seq-progress.tex)
- Measured `while` under higher-order control · [PDF](docs/while-progress.pdf) · [Japanese summary](docs/while-progress.ja.md) · [LaTeX](docs/while-progress.tex) · [Exact checks](python/check_while_clock.py)

**Status.** Both notes are implemented in the Lean executable and formal proof suite.

- *Finite programs.* The executable compiler runs the dagger-free side-output stack machine of
  the first note (`Qif/Machine/`). Its correctness, totality, uniqueness, determinism, progress and
  dagger-freeness are proved in Lean for every well-typed derivation (`QifProof/Machine/`).
- *Measured `while`.* The C-mode rule `while x => S` of the second note is in the surface
  language (`Qif/Frontend/`) and compiled by `Qif/While/`. A loop body is compiled once, by the
  same finite machine, into a *template*; the templates are then run by the coherent **SWAP clock**,
  one round per measurement of the running bit `p₀`, unfolding the call frontier lazily by one
  layer per round. `qifc --rounds R` emits the resulting adaptive OpenQASM 3 program, its flat
  listing, a Unicode or SVG drawing, size statistics, and an exact round-by-round simulation. The
  graded loop equation, the clock recurrence and transfer identity, the lazy-unfolding preservation
  theorem, operational progress, measurement completeness, the marked dilation lemma, and the
  bridge from the executable clock unfolder (`Qif/While/{Template,Clock}.lean`) to the clock
  proofs (`QifProof/While/Bridge.lean`) are proved in Lean (`QifProof/While/`). The graded
  adequacy `Return≤n = Σ_{k≤n} C_{M,k}` is proved in Lean for first-order constant-step loop
  chains; for the whole language it is the paper proof of the second note. The four `while`
  benchmarks are kernel-checked exactly through round 8 (`CheckWhileClock.lean`), and the full
  surface-to-clock pipeline on `examples/while_*.qif` and `examples/bad/while_*.qif` is
  kernel-checked in `QifProof/Test/While.lean`.

---

## Features

- **Higher-order quantum control plus measurement.** The surface language has two checking
  modes. Q-mode is the pure λ_qif of the arXiv paper: linear functions, the sequential
  connective `◁`, `qif` returning functions, `await`, `expose`, `assocL`/`assocR`, `interch`,
  gates and kets. C-mode adds `meas`, `Bool`, classical `if`, reusable global definitions, and
  the measured loop `while x => S`, as in the QC-QC arXiv paper. `embed { … }` moves from C-mode
  into Q-mode. Three dialects (`new`, `lics`, `qcqc`) fix which branch of `qif` is `then`.
- **A verified, dagger-free pipeline.** `elaborate → dilate → simplify → compile → lower`:
  1. *elaboration* of the surface syntax into an intrinsically typed derivation, with automatic
     synthesis of context splits and exchanges;
  2. *syntactic dilation* of measurements, Booleans, classical `if` and globals into pure
     λ_qif, with environment inputs `α` (prepared in `|1⟩`) and environment sinks
     `ζ : Q ⊸ I` (traced out);
  3. *simplification* (pushing applications into `qif` branches, β-reduction), which removes
     higher-order cuts; it is optional, and both pipelines are verified;
  4. *compilation* by the deterministic stack machine of `docs/seq-progress.tex`: values and
     plans `T_A(n, e)` that owe `e` *side outputs* to their context, with `n − e = w(A)`; linear
     `bind`, the structural `split`, both associations, `expose`/`await`, and `quote`/`read`.
     The output is a **forward** instruction list: every gate is a gate symbol of the source, no
     adjoint is ever built, and no closure ancilla or work register is allocated;
  5. *flat lowering* to a list of qubit gates with positive and negative controls.
- **Unbounded measured `while` on a coherent SWAP clock.** A one-hot position register
  `(p₀, p₁, …, p_J)` marks whether a branch is running (`p₀`) or waiting at call site `j`
  (`p_j`). Forward gates fire under `p₀ = 1 ∧ g`; a wait is `wait_j^g = SWAP(p₀, p_j)^g`, guarded
  by the branch condition `g` only, so the same SWAP both parks a running amplitude and releases
  the one that was already waiting. Only `p₀` is measured at the end of a round; on outcome `0`
  the pending state is kept intact, one more layer of call templates is attached, and the next
  round starts. Nothing is ever uncomputed.
- **Exact simulation.** A sparse simulator over the cyclotomic field ℚ(ζ₈) (numbers
  `a + bω + cω² + dω³`, `ω = e^{iπ/4}`, rational `a, b, c, d`) extracts the Stinespring
  isometry, the Choi matrix and output states of finite programs, and the per-round halting
  probabilities, cumulative outputs and conditional states of `while` programs, with no rounding
  error.
- **Circuit synthesis and visualisation.** OpenQASM 3 (`ctrl @` / `negctrl @`, mid-circuit
  `measure p[0]` for `while`) and OpenQASM 2 (`qelib1.inc` decompositions) output, a text
  circuit diagram (`--emit viz`) and an SVG rendering (`--emit svg`), both of which mark the wait
  SWAPs and the end-of-round measurement of `p₀`.
- **Unconditional soundness and adequacy proofs.** The compiled circuit realises the denotation
  of every well-typed finite program (including higher-order open terms, for an arbitrary
  interpretation of the gate symbols), the compiler terminates on every well-typed program, and
  the traced, `|1⟩`-prepared reading of the compiled (and lowered) circuit equals the program's
  CPM semantics. The proofs contain zero `sorry`, no custom axioms and no `native_decide`; the
  headline theorems depend only on Lean's three standard axioms `propext`, `Classical.choice`
  and `Quot.sound`. This is machine-checked at build time by `QifProof/Audit.lean`
  (`#print axioms` under `#guard_msgs`, so any regression fails `lake build`).

## Quickstart

Requirements: [elan](https://github.com/leanprover/elan) (which installs the toolchain pinned in
`lean-toolchain`, Lean 4.36.0) and Lake. There are no external Lean packages. Python 3.10+ with
NumPy is needed only for the optional floating-point cross-check `python/qcqc_bridge.py`;
`python/check_while_clock.py` uses only the standard library.

~~~sh
lake build                          # build the compiler and check every proof
lake exe smoke                      # SWITCH through both pipelines, the regression suite, while SWITCH
lake exe qifc examples/switch.qif   # compile the quantum SWITCH to OpenQASM 3
~~~

> On macOS 27, `lake exe smoke` stopped with a dyld error under Lean 4.19.0; the toolchain was
> raised to 4.36.0 to fix this.

### Finite programs

~~~sh
lake exe qifc examples/switch.qif --emit stats            # sizes: machine steps, IR, qubits, gates
lake exe qifc examples/switch.qif --emit ir               # elaborated program and Q-mode body
lake exe qifc examples/switch.qif --emit flat             # flat qubit circuit
lake exe qifc examples/switch.qif --emit qasm2            # OpenQASM 2.0
lake exe qifc examples/switch.qif --emit viz              # text circuit diagram
lake exe qifc examples/switch.qif --emit svg --out switch.svg  # SVG diagram for a browser
lake exe qifc examples/switch.qif --emit sim              # exact Choi matrix in ℚ(ζ₈)
lake exe qifc examples/switch.qif --emit sim --input "+0" # output state on |+⟩|0⟩
lake exe qifc examples/switch.qif --no-simplify --emit stats
lake exe qifc --example switch --dialect new
python3 python/qcqc_bridge.py                             # independent NumPy cross-check
~~~

`--emit stats` on the SWITCH prints:

~~~text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile
neg. cuts   : 0 (negative ports of cut formulas)
machine     : 10756 step(s)
IR nodes    : 10395
IR records  : 777
preparation : 0 qubit(s) in |0⟩ (consumed; no work register)
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
~~~

`--emit sim` ends with
`P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4`, and
`--emit sim --input "+0"` prints the exact output state on that input together with every
outcome probability and the Z/X marginals of each output qubit, including
`X basis: P(+) = 3/4 ≈ 0.750000` for the control `ret.1` (on `q[6]`, the same physical qubit as
the input `c`).

### Programs with `while`

A program that contains `while` is compiled to a *bounded-horizon* clock program: `--rounds R`
emits rounds `0 … R` (default `4`; each round ends with one measurement of `p[0]`).

~~~sh
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"                  # round-by-round trace
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0" --measure-sites  # decoherence check (255/512)
lake exe qifc examples/while_switch.qif --rounds 2                                          # adaptive OpenQASM 3
lake exe qifc examples/while_switch.qif --rounds 1 --emit viz                               # p0, p_j, wait SWAPs, [M]
lake exe qifc examples/while_switch.qif --rounds 2 --emit svg --out while_switch.svg
lake exe qifc examples/while_switch.qif --rounds 4 --emit stats
lake exe qifc examples/while_coin.qif   --rounds 6 --emit sim --input "0"
lake exe qifc examples/while_two.qif    --rounds 6 --emit sim --input "+0"
lake exe qifc examples/while_nested.qif --rounds 6 --emit sim --input "0"
python3 python/check_while_clock.py                                                         # exact cross-check, rounds 0..8
~~~

Wire roles in the emitted circuits: `prog` (program inputs/outputs), `alpha` (environment
inputs, prepared in `|1⟩`), `zeta` (environment sinks, traced out) and `zero` (the preparation
qubits `z0, z1, …` of register injections such as the constant kets of Q-mode, prepared in `|0⟩`
and consumed by the circuit; e.g. `examples/bell.qif` compiles to `h; cx` on `z0, z1`). There is
no work register and no closure ancilla. A `while` program adds the position register `p`:
`p[0]` (the running bit, prepared in `|1⟩` and measured at the end of every round) and one wait
bit `p[j]` per call site (prepared in `|0⟩`). Run `lake exe qifc --help` for all options
(`--width N` wraps wide diagrams into panels; `--out FILE` writes to a file).

## The running example: the quantum SWITCH

~~~text
def Dz = λu. if meas u then |1⟩ else X |1⟩       -- Z-basis dephasing (measure, re-prepare)
def Dx = λu. let d = Dz in H (d (H u))           -- X-basis dephasing

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f (g y))
    in (h x ◁ q)
    |> await
  }
~~~

With control `|+⟩` and target `|0⟩`, measuring the control in the X basis gives `+` with
probability **3/4**. If, in one branch only, the two channels' environment records are stored by
*execution order* instead of by *channel*, the interference disappears and the probability drops
to **1/2**, although the corrupted map is still trace preserving. This is why the compiler issues
environment IDs per channel instance and shares them between the coherent branches of a `qif`.
Both numbers are checked exactly in the Lean kernel (`decide +kernel`), for the unsimplified
pipeline (higher-order cuts with three negative ports in the hand-built term) and the simplified
one (none). Both lower to the same 8-qubit, 18-gate circuit.

## The second running example: a SWITCH of an unbounded loop

~~~text
def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then
      (true ⊗ X x)
    else
      (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  embed {
    let h ◁ q =
      qif c then (λy. f (Z y)) else (λy. Z (f y))
    in (h x ◁ q)
    |> await
  }
~~~

`F` tosses a fair coin each round; on heads it applies `X` and loops again, on tails it exits
with the state. A run that exits after `r` body entries has applied `X^{r−1}`, and the two
orders `F∘Z` and `Z∘F` differ by the sign `(−1)^{r−1}`. With control `|+⟩` and target `|0⟩`,
only odd `r` contributes to `+`:

~~~text
P(+) through round  1, 3, 5, 7  =  1/2, 5/8, 21/32, 85/128   →   2/3
~~~

The compiled circuit reaches these values because a single logical call `[1]` of `f` owns one
environment block that is shared by both arms of the `qif`, while the two *call sites* of
`f` (before and after `Z`) get separate wait bits `p[1]`, `p[2]`. Measuring *which* wait site
holds the state after round 0 would distinguish the two orders and destroys the interference: the
probability then tends to **1/2** (`255/512` through round 8). Both curves are kernel-checked
(`Qif.While.Test.switch_rounds_8`, `Qif.While.Test.switch_measured_8`, and
`switch_totals_8` / `switch_measured_wait_8` / `switch_measured_wait_lt_unmeasured`).

An excerpt of the exact round-by-round trace (`lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"`):

~~~text
Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)    P(returned by r)    pending after r
  0      0 ≈ 0.000000      0 ≈ 0.000000        1 ≈ 1.000000
  1      1/2 ≈ 0.500000    1/2 ≈ 0.500000      1/2 ≈ 0.500000
  2      1/4 ≈ 0.250000    3/4 ≈ 0.750000      1/4 ≈ 0.250000
  3      1/8 ≈ 0.125000    7/8 ≈ 0.875000      1/8 ≈ 0.125000
  ...
  8      1/256 ≈ 0.003906  255/256 ≈ 0.996094  1/256 ≈ 0.003906

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret.0    ret.1
  0      0        0
  1      1/4      1/2
  2      3/8      1/2
  3      7/16     5/8
  ...
  7      127/256  85/128
  8      255/512  85/128

Conditional on returning by round 8 (divide by 255/256):
  ret.1 (q[0], the same physical qubit as input c): P(0 | returned) = 1/2 ≈ 0.500000    P(+ | returned) = 2/3 ≈ 0.666667
~~~

Adding `--measure-sites` changes `ret.1` at round 8 to `255/512` (`P(+ | returned) = 1/2`).

## Compilation policy

1. The surface syntax is elaborated into a typed derivation. In C-mode a channel that contains
   measurements is bound to a linear variable; if its type is Bool-free it can be used inside
   Q-mode, which is entered with `embed`. The internal `mux` lists arm 0, then arm 1, and
   returns the control last. In the LICS dialect `then` is arm 0; in the arXiv paper (QC-QC)
   and the default `new` dialect `then` is arm 1. The QC-QC dialect inserts an `await` and a
   swap around a first-order result.
2. The syntactic dilation of the arXiv paper turns `Bool` into `Q`, auxiliary inputs into free
   `Q` variables, and environment outputs into free `Q ⊸ I` variables. The latter are negative
   ports of the context, hence physical output wires. Every instantiation of a global definition
   gets fresh environment IDs, shared by the branches that use the same binding; matching them
   by call order would change the interference.
3. Applications are pushed into each branch of a `mux` and β-reduced, type-preservingly.
   Environment wires are never renumbered. The pipeline also runs without this optimisation.
4. A preparation pass replaces each register injection by a closure over fresh zero-initialised
   qubits. The pure derivation is then normalised by the stack machine of
   `docs/seq-progress.tex`: a value of type `A` may owe `e` side-output wires to its context
   (`n − e = w(A)` for `n` input wires), so negative-width closures and controls that pass
   through a function are represented directly. A sequence plan always splits (`split`), the
   result is read back (`read`) into a forward instruction list, and the list is arranged to
   the boundary `Γ⁺ A⁻ Z → Γ⁻ A⁺` of `Γ ⊢ A` (`Z` = the preparation qubits).
5. Environment inputs are prepared in `|1⟩` and environment outputs are traced out at the end;
   preparation qubits start in `|0⟩` and are consumed by the circuit. There is no work register.
   The target is a known circuit description; QC-QC realisations that use an external slot
   exactly once are out of scope.
6. A `while x => S` with first-order state `X` is compiled through its body: each loop body
   becomes a template `λx. let (b, y) = S[x] in cif b then call_next(y) else y`, compiled once by
   the finite machine with the recursive call left as a *slot*. Each logical call `a` owns a
   private environment register (shared by both arms of any `qif` that mentions it); each
   syntactic call site `j` owns a wait bit `p_j`.
7. The clock program runs round by round: one sweep over the current one-layer unfolding, with
   gates under `p₀ = 1 ∧ g` and waits `SWAP(p₀, p_j)^g`, then a measurement of `p₀` alone.
   Outcome `1` returns the data (and discards the position and environment registers); outcome
   `0` keeps the pending state, attaches one more layer of templates at the frontier, and starts
   the next round. `--rounds R` fixes how many rounds are emitted; the probability that a run is
   still pending after round `R` is printed by the simulator.

## Repository structure

| Path | Contents |
|---|---|
| `Qif/` | The executable compiler. |
| `Qif/Frontend/` | Lexer, parser, elaborator (type checking, linearity, modes, dialects, `while`) and pretty-printer for `.qif` files. |
| `Qif/Syntax.lean` | Intrinsically typed terms `Term m Γ a`, indexed by mode, context and type; context splits `Split` and exchanges `Exchange` are data. |
| `Qif/Algebra/` | Exact scalars: `QOmega` = ℚ(ζ₈) and the `Scalar` / `CliffordT` classes. |
| `Qif/Circuit/` | Ports, the typed forward circuit IR (gates, block permutations, regrouping, composition, `mux`; no adjoint), flat lowering. |
| `Qif/Dilate.lean`, `Qif/Simplify.lean`, `Qif/Compiler.lean` | Dilation, simplification and the pipeline (`compileQ`, `pipeline`). |
| `Qif/Machine/` | The seq-progress machine: forward instruction lists `Circ`, the preparation pass, values/plans/environments with side outputs, the rules (`eval`, `ap`, `bind`, `invoke`, `split`, `read`) and the deterministic stack machine. |
| `Qif/While/` | The `while` back end (`Template.lean`, `Clock.lean`, `Sim.lean`, `Emit.lean`): template extraction and finite compilation (`compileWhile`), one-layer unfolding (`unfold`), the SWAP-clock instruction set (`sweep`), the round-by-round sparse simulator (`CSim`), and OpenQASM 3 / flat / viz / SVG / stats / IR / sim printers. |
| `Qif/Sim.lean`, `Qif/Channel.lean` | Sparse exact simulator; Stinespring isometry, Choi matrix and output states. |
| `Qif/Qasm.lean` | OpenQASM 3 and OpenQASM 2 printers and the annotated flat listing. |
| `Qif/Viz.lean` | Circuit diagrams: Unicode text (`--emit viz`) and SVG (`--emit svg`). |
| `Qif/Simulate.lean` | Exact simulation on a given input (`--emit sim --input SPEC`): output state, outcome probabilities, marginals, Choi cross-check. |
| `Qif/ParamNames.lean` | Source names of `main`'s parameters, used for wire labels. |
| `Qif/Examples/` | The SWITCH and the regression suite as Lean terms. |
| `QifProof/` | The proofs. |
| `QifProof/Linear/`, `QifProof/Algebra/` | Matrices indexed by port lists, Kronecker products, partial traces, finite sums. |
| `QifProof/Circuit/` | Unitarity of every circuit, `mux` correctness, flat lowering. |
| `QifProof/Semantics/` | Pure semantics `⟦t⟧_Q`, CPM semantics, simplification and dilation correctness. |
| `QifProof/Machine/` | Witness tensors, rule specifications and their soundness (`Sound*.lean`), the logical relation and termination (`Good.lean`), determinism and progress (`Exec.lean`), the preparation pass (`PrepSem.lean`), the headline theorems (`Root.lean`) and gate provenance (`DaggerFree.lean`). |
| `QifProof/While/` | The `while` calculus: graded loop series (`GradedLoop.lean`), one-hot clock algebra and transfer identity (`Clock.lean`), lazy unfolding (`Unfold.lean`), operational progress (`Progress.lean`), marked dilation and graded adequacy (`Adequacy.lean`), executable-to-proof bridge (`Bridge.lean`), exact benchmark checks (`CheckWhileClock.lean`). |
| `QifProof/Dilate.lean`, `QifProof/Sim.lean` | Dilation typing; simulator correctness. |
| `QifProof/Test/` | Kernel-checked tests: the worked traces of `seq-progress.tex` pp. 15–17, SWITCH, regressions, frontend, lowering, and measured `while` (`While.lean`). |
| `QifProof/Audit.lean` | Axiom audit: `#print axioms` of every headline theorem and kernel-checked test under `#guard_msgs`. |
| `Cli.lean` | The `qifc` command-line compiler. |
| `Main.lean` | `lake exe smoke`: SWITCH through both pipelines, the regression suite and `while` SWITCH. |
| `examples/` | Example programs (`switch.qif`, `switch_ascii.qif`, `switch_lics.qif`, `choose_gate.qif`, `qcqc_choose.qif`, `dephase.qif`, `bell.qif`, `while_coin.qif`, `while_switch.qif`, `while_two.qif`, `while_nested.qif`). |
| `examples/bad/` | Programs that must be rejected, one per type error class. |
| `docs/` | Manuals, the architecture plan, the design note and the research notes. |
| `python/` | The NumPy prototype (`qif_machine.py`), the hand-dilated SWITCH cross-check (`qcqc_bridge.py`) and the exact SWAP-clock check (`check_while_clock.py`). |

## Headline theorems

The compiler theorems hold for **every** well-typed derivation, with no hypothesis on the shape
of its cuts. Q-mode statements hold for any scalar type with **any** interpretation of the gate
symbols (`[Scalar K] [GateInterp K]`); the CPM and lowering statements use the standard
Clifford+T interpretation (`[Scalar K] [CliffordT K]`, e.g. ℚ(ζ₈)).

### Finite programs

| Theorem | Statement in words | File |
|---|---|---|
| `Qif.compileQ_sem`, `Qif.compileQ_denote` | Semantics preservation: with its preparation qubits in `|0⟩`, the compiled circuit denotes `⟦t⟧_Q`. | `QifProof/Machine/Root.lean` |
| `Qif.compileQ_total` | Termination: for every Q derivation the compiler succeeds once the step budget is large enough. | `QifProof/Machine/Root.lean` |
| `Qif.compileQ_unique` | The compiled result does not depend on the step budget. | `QifProof/Machine/Root.lean` |
| `Qif.pipeline_adequate` | CPM adequacy: `⟦M⟧_CPM` is the environment-weighted doubled amplitude of the circuit of `dilate → (simplify) → compile`. | `QifProof/Machine/Root.lean` |
| `Qif.compileQ_lower`, `Qif.pipeline_lower_adequate` | The same through flat lowering, which always succeeds. | `QifProof/Machine/Root.lean` |
| `Qif.compileQ_gates`, `Qif.pipeline_gates` | Dagger-freeness: every gate of the compiled list is a gate symbol of the source Q derivation (for the C-mode pipeline, of the dilated body). | `QifProof/Machine/DaggerFree.lean` |
| `Qif.Cmd.rule_wp`, `Qif.Runs.sound` | Every machine rule meets its witness-tensor specification, hence so does every run. | `QifProof/Machine/Root.lean`, `Spec.lean` |
| `Qif.normalize_runs` | Every derivation normalises (logical relation, fundamental lemma). | `QifProof/Machine/Good.lean` |
| `Qif.State.step_deterministic`, `Qif.State.step_eq_none_iff`, `Qif.exec_of_runs` | The stack machine is deterministic, a state is stuck iff it is final, and the executor reaches every run. | `QifProof/Machine/Exec.lean` |
| `Qif.lower_denote_eq` | If `lower c = .ok f`, then `⟦f⟧ = P_out ⬝ ⟦c⟧ ⬝ P_in†`: the flat qubit circuit is the structured circuit up to qubit relabelling. | `QifProof/Circuit/Lower.lean` |
| `Qif.denoteQ_simplify` | Simplification preserves the pure semantics `⟦t⟧_Q`, for every budget. | `QifProof/Semantics/Simplify.lean` |
| `Qif.cpm_eq_dilate` | Dilation is correct: `⟦M⟧_CPM` is the dilated pure tensor with environment inputs in `|1⟩` and environment sinks traced. | `QifProof/Semantics/Adequacy.lean` |
| `Qif.Circuit.denote_unitary` | Every circuit of the IR denotes a unitary. | `QifProof/Circuit/Semantics.lean` |
| `Qif.dilate_typed`, `Qif.dilate_quantum` | Dilation is total and type-preserving and its output is Bool-free. | `QifProof/Dilate.lean` |
| `Qif.Sim.run_spec`, `Qif.Sim.apply_eq_denote` | The sparse exact simulator computes the matrix semantics. | `QifProof/Sim.lean` |
| `Qif.Test.SeqProgress.traceI_sem` and others | The worked traces of `seq-progress.tex` pp. 15–17 compile to the expected flat circuits (kernel-checked), which compute the source semantics. | `QifProof/Test/SeqProgress.lean` |
| `Qif.Examples.SwitchTest.simp_plus`, `…raw_swapped` | SWITCH: `P(+) = 3/4` on `|+⟩|0⟩`; with one branch's environments swapped by execution order, `P(+) = 1/2`; both pipelines give the SWITCH Choi matrix. | `QifProof/Test/Switch.lean` |
| `Qif.Examples.SwitchAdequacy.switchSimp_adequacy`, `…switchRaw_adequacy` | The CPM semantics of SWITCH is the traced reading of the lowered 8-qubit circuit of either pipeline. | `QifProof/Test/SwitchAdequacy.lean` |
| `Qif.Frontend.Test.switch_simp_plus` and others | The surface program `examples/switch.qif` elaborates, compiles and yields `3/4`; dialects agree; every `examples/bad/` program is rejected with the expected error. | `QifProof/Test/Frontend.lean` |

### Measured `while` and the SWAP clock

| Theorem | Statement in words | File |
|---|---|---|
| `whileLoop_fixpoint`, `whileLoop_unique` | The graded series `W₀ = 0`, `W_{k+1} = B_k + Σ_{i+j=k} W_i ∘ D_j` is the unique solution of `W(u) = u·B(u) + u·W(u)·D(u)`. | `QifProof/While/GradedLoop.lean` |
| `whileLoop_const`, `returnLe_const` | For a constant step `(B₀, D₀)`: `W_{r+1} = B₀ ∘ D₀^r`, and the cumulative return is `Σ_{r<n} B₀ ∘ D₀^r`. | `QifProof/While/GradedLoop.lean` |
| `telescoping_eq`, `telescoping_le` | Trace telescoping: `Σ_{r<m} Tr(B D^r ρ) + Tr(D^m ρ)` equals `Tr ρ` for a trace-preserving step `B + D`, and is at most `Tr ρ` for a trace-non-increasing one. | `QifProof/While/GradedLoop.lean` |
| `ctrlGate_preserves_oneHot`, `waitGate_preserves_oneHot` | Gates under `p₀ = 1 ∧ g` and wait SWAPs under `g` alone preserve the one-hot position subspace. | `QifProof/While/Clock.lean` |
| `sector_ctrlGate_wait`, `sector_waitGate_other` | A gate, or a wait at another site, never touches the amplitude parked at a wait site. | `QifProof/While/Clock.lean` |
| `ClockInstr.swapClock_recurrence` | The wait recurrence `a_i(r) = (I − P) a_{i−1}(r) + P a_{i−1}(r − 1)`. | `QifProof/While/Clock.lean` |
| `aAfter_eq_transferPoly`, `roundReturned_eq_transferPoly` | Transfer identity: the amplitude returned in round `r` is `[z^r] U_L(z) v`, with the delay polynomial `(I − P_g) + z P_g` per wait. | `QifProof/While/Clock.lean` |
| `earliest_arrival`, `unfolding_preservation` | A call at depth `d` cannot be reached before round `d`; extending the unfolding by one layer leaves every round `r ≤ n` unchanged. | `QifProof/While/Unfold.lean` |
| `measurement_completeness`, `trace_haltReturn_add_contState` | The `p₀` measurement is a complete instrument: halted mass plus continuing mass equals the mass before measuring. | `QifProof/While/Progress.lean` |
| `while_operational_progress`, `zero_halting_still_progresses`, `detStep_deterministic` | Every reachable non-final configuration has a unique deterministic step or a complete `p₀` instrument, even when the halting mass of a round is 0. | `QifProof/While/Progress.lean` |
| `marked_dilation_channel` | Marked dilation: the round-`r` channel is the environment-traced doubled transfer coefficient of round `r`. | `QifProof/While/Adequacy.lean` |
| `loopChain_roundChannel_eq_whileLoop`, `returnLe_eq_gradedSum` | Graded adequacy for first-order constant-step loop chains: `Return≤n = Σ_{k≤n} C_{M,k}`. | `QifProof/While/Adequacy.lean` |
| `returnLe_monotone_loewner`, `returnInf_leastFixpoint` | `Return≤n` increases in the Loewner order, and its limit is the least fixpoint `μL.(B + L ∘ D)`. | `QifProof/While/Adequacy.lean` |
| `unfold_sites_nodup`, `unfoldToClockInstrs_distinctSites`, `compileStep_pipeline`, `compileWhile_root_pipeline` | Every compiled `WProgram` unfolds with bounded, distinct wait sites, transfers to `ClockInstr` with `DistinctSites` / `roundReturned_eq_transferPoly` / `marked_dilation_channel`, and compiles its templates via `Qif.pipeline`. | `QifProof/While/Bridge.lean` |
| `switch_check_8`, `two_check_8`, `nested_check_8`, `mixed_check_8` and the `*_totals_8` | The four benchmarks (SWITCH of a loop, two loops, nested loops, partial divergence) run exactly in ℚ(ζ₈) through round 8 with the expected halting, pending and `P(+)` values. | `QifProof/While/CheckWhileClock.lean` |
| `switch_measured_wait_lt_unmeasured` | Measuring the wait site after round 0 strictly lowers `P(+)` (`255/512 < 85/128` through round 8). | `QifProof/While/CheckWhileClock.lean` |
| `Qif.While.Test.switch_rounds_8`, `switch_measured_8`, `two_rounds_6`, `nested_rounds_6`, `switch_compiles_and_bridges` | End-to-end surface-to-clock pipeline (`elabProgram → compileWhile → unfold → CSim`) and rejection tests (`HigherOrderWhile`, `WhileInQMode`, `WhileCapture`) checked by `decide +kernel`. | `QifProof/Test/While.lean` |

## Trust base

- The Lean 4 kernel and the three standard axioms above.
- The executable `qifc` runs the same Lean definitions that the theorems are about; the
  OpenQASM printers in `Qif/Qasm.lean` and `Qif/While/Emit.lean`, the diagram printers in
  `Qif/Viz.lean` and `Qif/While/Emit.lean`, the input-state reports of `Qif/Simulate.lean` and
  `Qif/While/Emit.lean`, and the command-line driver are small, unverified layers on top of the
  verified flat circuit, the verified clock instruction semantics and the verified simulator.
- For `while`, the scope of the machine-checked adequacy is stated above; the whole-language
  statement is the paper proof of `docs/while-progress.tex`, and the four benchmarks plus the
  surface-to-clock pipeline are checked exactly in the kernel.
- The Python code in `python/` is an independent cross-check only.

## Reproducing the checks

~~~sh
lake clean && lake build      # rebuilds everything, including QifProof/Audit.lean
lake exe smoke                # expect "regressions: all pass (16 cases × 2 pipelines)" + while SWITCH
python3 python/check_while_clock.py            # exact SWAP-clock check through round 8
grep -rn "sorry\|native_decide" Qif QifProof   # expect only comments and documentation
~~~

See the [English Manual](docs/manual.md), chapter 7, for the full verification guide.
