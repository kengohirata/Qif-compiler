# Qif

**Qif** is a verified Lean 4 compiler and exact simulator for a quantum programming language that combines **higher-order coherent control** ($\lambda_{\mathrm{qif}}$, [arXiv:2607.15926](https://arxiv.org/abs/2607.15926)) with **quantum measurement, classical control, and unbounded measured `while` loops** (from the companion QC-QC arXiv paper and research notes).

You can write programs that bind measuring channels or unbounded loops, place them into a coherent superposition of execution orders (the quantum SWITCH), apply the resulting supermap to a target state, and release the control qubit afterward. Qif compiles such programs down to flat, forward-only qubit circuits and OpenQASM—never inverting a gate, never allocating closure ancillas, and never uncomputing finished loop iterations. Every main theorem in the formal development is machine-checked in Lean 4 with zero `sorry`, zero custom axioms, and zero `native_decide`.

**Documentation:** [User & Developer Manual (English)](docs/manual.md) · [User & Developer Manual (Japanese)](docs/manual.ja.md) · [Operational Semantics Paper (PDF)](docs/operational-semantics.pdf) · [LaTeX](docs/operational-semantics.tex) · [Architecture Plan](docs/architecture-plan.md) · [Design Note](docs/qcqc-qif-design.md)

**Research notes**

- Finite cut elimination with side outputs · [PDF](docs/seq-progress.pdf) · [Japanese summary](docs/operational-semantics.ja.md) · [LaTeX](docs/seq-progress.tex)
- Measured `while` under higher-order control · [PDF](docs/while-progress.pdf) · [Japanese summary](docs/while-progress.ja.md) · [LaTeX](docs/while-progress.tex) · [Exact checks](python/check_while_clock.py)

---

## Two Core Ideas

1. **Dagger-free finite compilation via side outputs (`Qif/Machine/`).**
   Higher-order linear types can have negative signed width $w(A) = a^+ - a^-$: for instance, $w(Q \multimap (Q \multimap Q)) = -1$. Rather than closing negative ports with circuit adjoints ($U^\dagger$) or closure ancillas, Qif compiles every term into a plan $\mathcal{T}_A(n, e)$ taking $n$ input wires and returning $e$ explicit **side outputs** to its context, maintaining $n - e = w(A)$. A structural splitting lemma (`split`) factors $\mathcal{T}_{A \triangleleft B}(n, e)$ across `case` branches, so `assocR` and `expose` work unrestrictedly. The resulting circuit uses only forward occurrences of the source gates (`examples/switch.qif` compiles to 8 qubits and 18 forward gates).

2. **Unbounded `while` under coherent control via a SWAP clock (`Qif/While/`).**
   A `while` loop body is compiled once into a finite template whose recursive and nested calls remain as opaque slots (`Gate.call`). Distinct uses of a bound loop in two branches of a `qif` share one logical call address (hence one measurement environment), while each syntactic occurrence gets its own wait-position bit $p_j$ in a one-hot register $(p_0, p_1, \dots, p_J)$. In each round, gates execute under `p₀ = 1 ∧ g`, while each wait site executes $\mathrm{SWAP}(p_0, p_j)$ guarded by $g$ *alone*—simultaneously parking incoming amplitudes and resuming amplitudes waiting from earlier rounds. Measuring only $p_0$ at the end of a round returns halted branches while keeping waiting superpositions intact and extending the call frontier lazily by one layer.

---

## Quickstart

**Requirements:** [elan](https://github.com/leanprover/elan) (providing Lean `v4.36.0` as pinned in `lean-toolchain`) and Lake. Qif has no external Lean dependencies. Python 3.10+ (standard library only) runs `python/check_while_clock.py`.

```sh
lake build                            # Build compiler, simulator, and verify all proofs
lake exe smoke                        # Run SWITCH benchmarks, 16x2 regressions, and while SWITCH
lake exe qifc examples/switch.qif     # Compile the quantum SWITCH to OpenQASM 3.0
```

### Finite Example: The Quantum SWITCH (`examples/switch.qif`)

`Dz` dephases in the $Z$-basis via measurement, `Dx` conjugates `Dz` by $H$, and `main` puts their composition order under coherent control of `c`:

```text
def Dz = λu. if meas u then |1⟩ else X |1⟩
def Dx = λu. let d = Dz in H (d (H u))

def main = λ(c ⊗ x).
  let f = Dz in
  let g = Dx in
  embed {
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f (g y))
    in (h x ◁ q)
    |> await
  }
```

Inspect statistics, ASCII/SVG circuit diagrams, or run the exact $\mathbb{Q}(\zeta_8)$ simulator:

```sh
lake exe qifc examples/switch.qif --emit stats
lake exe qifc examples/switch.qif --emit viz --width 90
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

On input $|+\rangle \otimes |0\rangle$, the exact simulator confirms that the control output preserves coherence between the two orders, yielding $P(+) = 3/4$ (whereas an incoherent mixture gives $1/2$).

### Unbounded Loop Example: `while` under SWITCH (`examples/while_switch.qif`)

`F` flips a fair coin each iteration—applying $X$ and continuing on `true`, or halting on `false`—and `main` composes `F` with $Z$ under coherent control:

```sh
lake exe qifc examples/while_switch.qif --rounds 8 --emit stats
lake exe qifc examples/while_switch.qif --rounds 8 --emit qasm3
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0" --measure-sites
```

Through round 8, the halting probability is $255/256$, and $P(+ \mid \text{halted}) = 2/3$ exactly (converging to $2/3$ in the limit). Adding `--measure-sites` measures which wait site was entered after round 0, destroying the interference and dropping $P(+ \mid \text{halted})$ to $1/2$.

---

## CLI Summary (`qifc`)

```text
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N] [--out FILE]
     [--rounds R] [--measure-sites]
     (FILE.qif | --example switch)
```

| Flag | Purpose |
| --- | --- |
| `--emit TARGET` | Output format: `qasm3` (default), `qasm2`, `flat`, `viz`, `svg`, `stats`, `ir`, or `sim`. |
| `--dialect D` | Branch convention for `qif`: `new` (`then` = `\|1⟩`, default unless `#dialect` is set), `lics` (`then` = `\|0⟩`), or `qcqc` (first-order `Q ⊗ P`). |
| `--no-simplify` / `--budget N` | Disable the optional $\beta$/`mux` simplification pass, or set its AST size budget (default `4096`). |
| `--input SPEC` | Input state for `--emit sim`, e.g. `"+0"` (`\|+⟩ ⊗ \|0⟩`) or `"#0"` (basis index). Without it, finite programs print the Choi matrix. |
| `--rounds R` | Unfolding horizon $0 \dots R$ for programs with `while` (default `4`). |
| `--measure-sites` | (With `while` and `--emit sim`) Destructively measure the position register after round 0. |
| `--width N` / `--out FILE` | Line wrap width for `viz` (default `100`), or write output to `FILE`. |

---

## Repository Layout

| Path | Role |
| --- | --- |
| `Qif/Syntax.lean`, `Qif/Dilate.lean`, `Qif/Simplify.lean` | Intrinsically typed Q/C AST, syntactic dilation, optional $\beta$/`mux` simplifier |
| `Qif/Frontend/` | Total, kernel-friendly lexer, recursive-descent parser, and bidirectional linear elaborator |
| `Qif/Machine/` | Preparation pass (`Prep`), side-output values/plans (`Data`), forward IR (`Circ`), 6 rules (`Rules`), deterministic stack machine (`Stack`), first-order (`Type 0`) CEK machine (`CEK`) |
| `Qif/OpSem/` | Source quantum-classical SOS (`QuantumClassical`), coherent controlled-context SOS (`ControlledTerm`), syntactic online SWAP-clock (`WhileClock`) |
| `Qif/Circuit/` | Forward gate alphabet (`Gate`), structured circuits (`Basic`, `Ports`, `Route`), flat lowering (`Lower`) |
| `Qif/While/` | Loop slot numbering & templates (`Template`), lazy unfolding & SWAP clock (`Clock`), exact sparse simulator (`Sim`), OpenQASM/diagram emitters (`Emit`) |
| `Qif/{Qasm,Viz,Sim,Simulate,Channel,Compiler,ParamNames}.lean` | Pipeline driver, OpenQASM 2/3 & ASCII/SVG backends, exact $\mathbb{Q}(\zeta_8)$ simulator & Choi extractor |
| `QifProof/` | Formal verification library: exact algebra, linear maps, pure/CPM semantics, machine soundness/termination/dagger-freeness, `while` semantics & clock proofs, and kernel tests |
| `QifProof/Audit.lean` | Axiom audit (`#print axioms` guarded by `#guard_msgs`) covering every main theorem and test |
| `Cli.lean`, `Main.lean` | `qifc` compiler CLI and `smoke` test runner |
| `examples/`, `examples/bad/` | Valid `.qif` programs (`switch`, `while_switch`, etc.) and negative test cases |
| `python/check_while_clock.py` | Standalone exact $\mathbb{Q}(\sqrt{2})$ cross-check script for the four `while` benchmarks |

---

## Verification Summary (`QifProof`)

Every main theorem and kernel-checked benchmark is audited in [`QifProof/Audit.lean`](QifProof/Audit.lean) using `#print axioms` under `#guard_msgs`, ensuring that `lake build` fails if any `sorry`, custom axiom, or `native_decide` enters the trusted proof path. Only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

| Area | Key Verified Results | Module |
| --- | --- | --- |
| **Finite Machine & CEK** | Every rule satisfies its witness-tensor spec (`Cmd.sound`); total termination (`compileQ_total`), fuel independence (`compileQ_unique`), semantics preservation for arbitrary `[GateInterp K]` (`compileQ_sem`, `compileQ_denote`), first-order CEK determinism, progress, and exact agreement (`cekStep_deterministic`, `cek_progress`, `cek_terminates_and_agrees`), and gate provenance / dagger-freeness (`compileQ_gates`, `pipeline_gates`) | [`QifProof/Machine/Root.lean`](QifProof/Machine/Root.lean), [`CEK.lean`](QifProof/Machine/CEK.lean), [`DaggerFree.lean`](QifProof/Machine/DaggerFree.lean) |
| **Operational Semantics** | Source quantum-classical SOS safety, unique decomposition, progress, and graded/clock adequacy (`qc_subject_reduction`, `qc_decompose_unique`, `qc_progress`, `qc_graded_adequacy`, `qc_online_clock_adequacy`); coherent controlled-context SOS typing preservation, soundness, and SWITCH agreement (`ctrlStep_preserves_typing`, `ctrlStep_sound`, `ctrlStar_sound`, `switchOpSem_agrees_with_compileQ`); syntactic online SWAP-clock determinism, progress, and unfolding reachability (`online_deterministic`, `online_progress`, `online_unfold_reachable`) | [`QifProof/OpSem/QuantumClassical.lean`](QifProof/OpSem/QuantumClassical.lean), [`ControlledTerm.lean`](QifProof/OpSem/ControlledTerm.lean), [`WhileClock.lean`](QifProof/OpSem/WhileClock.lean) |
| **C-Mode & Lowering** | Syntactic dilation matches CPM semantics (`cpm_eq_dilate`); simplification preserves semantics (`sem_simplify`); flat lowering succeeds and preserves amplitudes (`Compiled.lower_ok`, `pipeline_lower_adequate`) | [`QifProof/Semantics/Adequacy.lean`](QifProof/Semantics/Adequacy.lean), [`Circuit/Lower.lean`](QifProof/Circuit/Lower.lean) |
| **Exact Simulator** | Sparse $\mathbb{Q}(\zeta_8)$ simulator agrees step-for-step with matrix denotation (`Sim.run_spec`, `Sim.apply_eq_denote`) | [`QifProof/Sim.lean`](QifProof/Sim.lean) |
| **Graded `while` Semantics** | Well-founded fixpoint $W(u) = u B(u) + u W(u) D(u)$ and uniqueness (`whileLoop_fixpoint`, `whileLoop_unique`), trace telescoping (`telescoping_eq`, `telescoping_le`) | [`QifProof/While/GradedLoop.lean`](QifProof/While/GradedLoop.lean) |
| **SWAP Clock & Unfolding** | Unitarity & one-hot preservation (`ctrlGate_unitary`, `waitGate_unitary`, `applyList_preserves_oneHot`); wait recurrence & transfer polynomial (`swapClock_recurrence`, `roundReturned_eq_transferPoly`); earliest arrival & unfolding preservation (`earliest_arrival`, `unfolding_preservation`) | [`QifProof/While/Clock.lean`](QifProof/While/Clock.lean), [`Unfold.lean`](QifProof/While/Unfold.lean) |
| **Progress & Adequacy** | Measurement completeness and full operational progress even at zero halting probability (`measurement_completeness`, `while_operational_progress`, `zero_halting_still_progresses`); marked dilation channel (`marked_dilation_channel`), first-order loop-chain adequacy & Löwner fixpoint (`returnLe_eq_gradedSum`, `returnInf_leastFixpoint`), and executable compiler bridge (`unfoldToClockInstrs_marked_dilation`, `compileStep_pipeline`) | [`QifProof/While/Progress.lean`](QifProof/While/Progress.lean), [`Adequacy.lean`](QifProof/While/Adequacy.lean), [`Bridge.lean`](QifProof/While/Bridge.lean) |
| **Kernel Benchmarks** | Exact round-8 verification of `switch`, `two`, `nested`, and `mixed` (`WhileClock.lean`), plus full surface-to-clock checks on `examples/while_*.qif` and `examples/bad/*.qif` | [`QifProof/Test/WhileClock.lean`](QifProof/Test/WhileClock.lean), [`QifProof/Test/While.lean`](QifProof/Test/While.lean) |

*(Note: Full-language graded adequacy $\operatorname{Return}_{\le n}(M) = \sum_{k=0}^n C_{M,k}$ beyond first-order constant-step loop chains is proved on paper in [`docs/while-progress.pdf`](docs/while-progress.pdf).)*
