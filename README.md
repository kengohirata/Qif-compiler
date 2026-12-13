# Qif: a verified compiler for higher-order quantum control with measurement

Qif is a compiler, written and verified in Lean 4, for a quantum programming language that
combines **higher-order coherent control** (the λ_qif calculus of Hirata–Tsukada,
[arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1), LICS 2026) with **measurement and
classical control** (from the QC-QC arXiv paper *A Physically-Realisable Quantum Programming
Language with Quantum-Controlled Quantum Channels*). A program can, for example, bind two
measuring channels, build a superposition of the two orders in which they are composed, apply it,
and only then release the control qubit: the quantum SWITCH. The compiler turns such programs
into flat qubit circuits and OpenQASM, and the very functions that run in the executable are the
ones proved correct, with exact arithmetic in ℚ(ζ₈) and no floating point anywhere in the
trusted path.

**Documentation:** [English Manual](docs/manual.md) ·
[Japanese manual (manual.ja.md)](docs/manual.ja.md) ·
[architecture plan](docs/architecture-plan.md) ·
[design note](docs/qcqc-qif-design.md) ·
[abstract machine (LaTeX)](docs/qif-machine.tex)

---

## Features

- **Higher-order quantum control plus measurement.** The surface language has two checking
  modes. Q-mode is the pure λ_qif of the arXiv paper: linear functions, the sequential
  connective `◁`, `qif` returning functions, `await`, `expose`, gates. C-mode adds `meas`,
  `Bool`, classical `if` and reusable global definitions, as in the QC-QC arXiv paper.
  `embed { … }` moves from C-mode into Q-mode. Three dialects (`new`, `lics`, `qcqc`) fix
  which branch of `qif` is `then`.
- **A verified pipeline.** `elaborate → dilate → simplify → compile → lower`:
  1. *elaboration* of the surface syntax into an intrinsically typed derivation, with automatic
     synthesis of context splits and exchanges;
  2. *syntactic dilation* of measurements, Booleans, classical `if` and globals into pure
     λ_qif, with environment inputs `α` (prepared in `|1⟩`) and environment sinks
     `ζ : Q ⊸ I` (traced out);
  3. *simplification* (pushing applications into `qif` branches, β-reduction), which removes
     higher-order cuts;
  4. *compilation* by a fixed post-order strategy into a typed reversible circuit IR, closing
     the negative ports of higher-order cuts with the macro `U; U†; SWAP; U`;
  5. *flat lowering* to a list of qubit gates with positive and negative controls.
- **Exact simulation.** A sparse simulator over the cyclotomic field ℚ(ζ₈) (numbers
  `a + bω + cω² + dω³`, `ω = e^{iπ/4}`, rational `a, b, c, d`) extracts the Stinespring
  isometry, the Choi matrix and output states with no rounding error.
- **Circuit synthesis and visualisation.** OpenQASM 3 (`ctrl @` / `negctrl @`) and OpenQASM 2
  (`qelib1.inc` decompositions) output, a text circuit diagram (`--emit viz`) and an SVG
  rendering (`--emit svg`).
- **Unconditional soundness and adequacy proofs.** Every pass is proved correct in Lean 4: the
  compiled circuit realises the denotation of every well-typed program, and the traced,
  `|1⟩`-prepared reading of the compiled circuit equals the program's CPM semantics. The proofs
  contain zero `sorry`, no custom axioms and no `native_decide`; the headline theorems depend
  only on Lean's three standard axioms `propext`, `Classical.choice` and `Quot.sound`. This is
  machine-checked at build time by `QifProof/Audit.lean` (`#print axioms` under
  `#guard_msgs`, so any regression fails `lake build`).

## Quickstart

Requirements: [elan](https://github.com/leanprover/elan) (which installs the toolchain pinned in
`lean-toolchain`, Lean 4.36.0) and Lake. There are no external Lean packages. Python 3.10+ with
NumPy is needed only for the optional independent cross-check in `python/`.

~~~sh
lake build                          # build the compiler and check every proof
lake exe smoke                      # run SWITCH through both pipelines and the regression suite
lake exe qifc examples/switch.qif   # compile the quantum SWITCH to OpenQASM 3
~~~

> On macOS 27, `lake exe smoke` stopped with a dyld error under Lean 4.19.0; the toolchain was
> raised to 4.36.0 to fix this.

More `qifc` invocations:

~~~sh
lake exe qifc examples/switch.qif --emit stats            # sizes: closures, records, qubits, gates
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

For example, `--emit stats` on the SWITCH prints:

~~~text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile
closures    : 0
IR records  : 976
work        : 1 → 1
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
~~~

`--emit sim` ends with
`P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4`, and
`--emit sim --input "+0"` prints the exact output state on that input together with every
outcome probability and the Z/X marginals of each output qubit, including
`X basis: P(+) = 3/4 ≈ 0.750000` for the control `ret.1` (on `q[6]`, the same physical qubit as
the input `c`). Run `lake exe qifc --help` for all options (`--width N` wraps wide diagrams into
panels; `--out FILE` writes to a file).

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
pipeline (three higher-order closures in the hand-built term) and the simplified one (no
closures).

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
4. The pure derivation is evaluated by a left-to-right post-order traversal. The boundary of
   `Γ ⊢ A` is `Γ⁺ A⁻ → Γ⁻ A⁺`. A cut connects positive ports first and closes negative ports
   one leaf at a time with `U(data,s); U†(data,t); SWAP(s,t); U(data,t)`; legality of every
   closure step is proved (Lemma 1 and the causal fundamental lemma).
5. Environment inputs are prepared in `|1⟩` and environment outputs are traced out at the end.
   Zero-initialised wires for `inj`, borrowed wires that are restored, and discarded environment
   wires are kept distinct. The target is a known circuit description; QC-QC realisations that
   use an external slot exactly once are out of scope.

## Repository structure

| Path | Contents |
|---|---|
| `Qif/` | The executable compiler. |
| `Qif/Frontend/` | Lexer, parser, elaborator (type checking, linearity, dialects) and pretty-printer for `.qif` files. |
| `Qif/Syntax.lean` | Intrinsically typed terms `Term m Γ a`, indexed by mode, context and type; context splits `Split` and exchanges `Exchange` are data. |
| `Qif/Algebra/` | Exact scalars: `QOmega` = ℚ(ζ₈) and the `Scalar` / `CliffordT` classes. |
| `Qif/Circuit/` | Ports, the typed circuit IR (gates, block permutations, regrouping, composition, `mux`, adjoint), the closure macro `closeFirst`, flat lowering. |
| `Qif/Dilate.lean`, `Qif/Simplify.lean`, `Qif/Compile.lean`, `Qif/Compiler.lean` | The three term passes and the pipeline. |
| `Qif/Machine.lean` | The abstract machine (`eval` / `ret` / `build` / `link`) that runs the compile strategy step by step. |
| `Qif/Sim.lean`, `Qif/Channel.lean` | Sparse exact simulator; Stinespring isometry, Choi matrix and output states. |
| `Qif/Qasm.lean` | OpenQASM 3 and OpenQASM 2 printers and the annotated flat listing. |
| `Qif/Viz.lean` | Circuit diagrams: Unicode text (`--emit viz`) and SVG (`--emit svg`). |
| `Qif/Simulate.lean` | Exact simulation on a given input (`--emit sim --input SPEC`): output state, outcome probabilities, marginals, Choi cross-check. |
| `Qif/ParamNames.lean` | Source names of `main`'s parameters, used for wire labels. |
| `Qif/Examples/` | The SWITCH and the regression suite as Lean terms. |
| `QifProof/` | The proofs. |
| `QifProof/Linear/`, `QifProof/Algebra/` | Matrices indexed by port lists, Kronecker products, partial traces, finite sums. |
| `QifProof/Circuit/` | Unitarity of every circuit, `mux` correctness, Lemma 1 for `closeFirst`, flat lowering. |
| `QifProof/Semantics/` | Pure semantics `⟦t⟧_Q`, CPM semantics, simplification and dilation correctness. |
| `QifProof/Compile/` | Compile soundness and adequacy, conditional on link legality and for first-order cuts. |
| `QifProof/Causal/` | The causal (affine `Caus`) logical relation and the fundamental lemma that discharges link legality: the unconditional headline theorems. |
| `QifProof/Machine.lean`, `QifProof/Dilate.lean`, `QifProof/Sim.lean` | Machine progress, determinism, termination, agreement with `compile`; dilation typing; simulator correctness. |
| `QifProof/Test/` | Kernel-checked tests: SWITCH, regressions, frontend, lowering, machine example. |
| `QifProof/Audit.lean` | Axiom audit: `#print axioms` of every headline theorem under `#guard_msgs`. |
| `Cli.lean` | The `qifc` command-line compiler. |
| `Main.lean` | `lake exe smoke`: SWITCH through both pipelines plus the regression suite. |
| `examples/` | Example programs (`switch.qif`, `switch_ascii.qif`, `switch_lics.qif`, `choose_gate.qif`, `qcqc_choose.qif`, `dephase.qif`, `bell.qif`). |
| `examples/bad/` | Programs that must be rejected, one per type error class. |
| `docs/` | Manuals, the architecture plan, the design note and the abstract machine in LaTeX. |
| `python/` | The NumPy prototype (`qif_machine.py`) and the hand-dilated SWITCH cross-check (`qcqc_bridge.py`). |

## Headline theorems

All theorems are stated for any scalar type `K` with `[Scalar K] [CliffordT K]` (in particular
ℚ(ζ₈)) and for **every** well-typed term; none carries a legality or first-order hypothesis
unless stated.

| Theorem | Statement in words | File |
|---|---|---|
| `Qif.linksLegal_all` | Every closure step of every cut of every pure derivation is non-signalling, so the closure macro is always legal (consequence of the causal fundamental lemma `Qif.Caus.fundamental`). | `QifProof/Causal/Fundamental.lean` |
| `Qif.compile_spec` | `compile t` meets the value specification eq. (1) for `⟦t⟧_Q`: on a zero work input it outputs zero work and acts as the denotation. | `QifProof/Causal/Headline.lean` |
| `Qif.compile_denote` | Entrywise form: `⟨y, w| C |x, 0⟩ = ⟦t⟧_Q(y, x)` if `w = 0`, else `0`. | `QifProof/Causal/Headline.lean` |
| `Qif.compile_simplify_denote` | The simplified program compiles to the semantics of the *original* program. | `QifProof/Causal/Headline.lean` |
| `Qif.adequacy` | For every C-mode program `M`, `⟦M⟧_CPM` equals the traced, `|1⟩`-prepared, clean-work reading of `compile (dilate M)`. | `QifProof/Causal/Headline.lean` |
| `Qif.adequacy_simplify` | The same for the simplified pipeline `compile (simplify (dilate M))`. | `QifProof/Causal/Headline.lean` |
| `Qif.lower_denote_eq` | If `lower c = .ok f`, then `⟦f⟧ = P_out ⬝ ⟦c⟧ ⬝ P_in†`: the flat qubit circuit is the structured circuit up to qubit relabelling. | `QifProof/Circuit/Lower.lean` |
| `Qif.denoteQ_simplify` | Simplification preserves the pure semantics `⟦t⟧_Q`, for every budget. | `QifProof/Semantics/Simplify.lean` |
| `Qif.cpm_eq_dilate` | Dilation is correct: `⟦M⟧_CPM` is the dilated pure tensor with environment inputs in `|1⟩` and environment sinks traced. | `QifProof/Semantics/Adequacy.lean` |
| `Qif.Circuit.closeFirst_denote` | Lemma 1: for non-signalling `U`, the closure macro denotes `Tr₁ U ⊗ I`. | `QifProof/Circuit/Close.lean` |
| `Qif.Circuit.denote_unitary` | Every circuit of the IR denotes a unitary. | `QifProof/Circuit/Semantics.lean` |
| `Qif.Machine.progress` | A configuration is stuck iff it is final. | `QifProof/Machine.lean` |
| `Qif.Machine.step_deterministic` | The machine is deterministic. | `QifProof/Machine.lean` |
| `Qif.Machine.terminates` | Every configuration reachable from `⟨eval D, []⟩` reaches the final configuration. | `QifProof/Machine.lean` |
| `Qif.Machine.run_eq_compile` | The machine reaches `⟨ret (compile D), []⟩` in exactly `cost D` steps and stops there. | `QifProof/Machine.lean` |
| `Qif.dilate_typed`, `Qif.dilate_quantum` | Dilation is total and type-preserving and its output is Bool-free. | `QifProof/Dilate.lean` |
| `Qif.Sim.run_spec`, `Qif.Sim.apply_eq_denote` | The sparse exact simulator computes the matrix semantics. | `QifProof/Sim.lean` |
| `Qif.Examples.SwitchTest.simp_plus`, `…simp_swapped` | SWITCH: `P(+) = 3/4` on `|+⟩|0⟩`; with one branch's environments swapped by execution order, `P(+) = 1/2`. Also `raw_plus`, `raw_swapped`, `simp_choi`, `raw_closures` (3), `simp_closures` (0). | `QifProof/Test/Switch.lean` |
| `Qif.Examples.SwitchAdequacy.switch_adequacy` | The CPM semantics of SWITCH is the traced reading of the pipeline's circuit. | `QifProof/Test/SwitchAdequacy.lean` |
| `Qif.Frontend.Test.switch_simp_plus` and others | The surface program `examples/switch.qif` elaborates, compiles and yields `3/4`; dialects agree; every `examples/bad/` program is rejected with the expected error. | `QifProof/Test/Frontend.lean` |

## Trust base

- The Lean 4 kernel and the three standard axioms above.
- The executable `qifc` runs the same Lean definitions that the theorems are about; the
  OpenQASM printers in `Qif/Qasm.lean`, the diagram printers in `Qif/Viz.lean`, the input-state
  report of `Qif/Simulate.lean` and the command-line driver are small, unverified layers on top
  of the verified flat circuit and the verified simulator.
- The Python code in `python/` is an independent, floating-point cross-check only.

## Reproducing the checks

~~~sh
lake clean && lake build      # rebuilds everything, including QifProof/Audit.lean
lake exe smoke                # expect "regressions: all pass (16 cases × 2 pipelines)"
grep -rn "sorry\|native_decide" Qif QifProof   # expect only comments and documentation
~~~

See the [English Manual](docs/manual.md), section 6, for the full verification guide.
