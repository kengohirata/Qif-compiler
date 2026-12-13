# The Qif Manual

*A verified compiler for higher-order quantum control with measurement, in Lean 4.*

Japanese version: [Japanese manual (manual.ja.md)](manual.ja.md) ·
Repository overview: [README](../README.md) ·
Design background: [design note](qcqc-qif-design.md), [architecture plan](architecture-plan.md),
[abstract machine (LaTeX)](qif-machine.tex)

---

## Contents

1. [Introduction and theory](#1-introduction-and-theory)
   1. [What Qif is](#11-what-qif-is)
   2. [Higher-order coherent control: λ_qif](#12-higher-order-coherent-control-λ_qif)
   3. [Measurement and classical control: the QC-QC arXiv paper](#13-measurement-and-classical-control-the-qc-qc-arxiv-paper)
   4. [Types, modes and ports](#14-types-modes-and-ports)
   5. [Why environment IDs are shared across coherent branches](#15-why-environment-ids-are-shared-across-coherent-branches)
   6. [What is proved, in one paragraph](#16-what-is-proved-in-one-paragraph)
2. [Installation, build and quickstart](#2-installation-build-and-quickstart)
3. [Surface language reference](#3-surface-language-reference)
4. [Compiler architecture and passes](#4-compiler-architecture-and-passes)
5. [Circuit synthesis, assembly, visualisation and simulation](#5-circuit-synthesis-assembly-visualisation-and-simulation)
6. [Formal verification and proof guide](#6-formal-verification-and-proof-guide)
7. [Appendix: glossary and file index](#7-appendix-glossary-and-file-index)

---

## 1 Introduction and theory

### 1.1 What Qif is

Qif is a compiler from a small, typed, linear quantum programming language to qubit circuits.
The language combines two lines of work:

- **Higher-order coherent control** from the λ_qif calculus of Hirata and Tsukada,
  [arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1) (LICS 2026). A quantum conditional
  `qif` may return *functions*, so a program can build a superposition of two different
  *processes* (for example, two orders of composing channels) and apply it later.
- **Measurement and classical control** from the QC-QC arXiv paper *A Physically-Realisable
  Quantum Programming Language with Quantum-Controlled Quantum Channels*: `meas`, the type
  `Bool`, the classical `if`, and reusable global definitions, together with the *syntactic
  dilation* that turns a program with measurements into a pure program plus environment wires.

The compiler is written in Lean 4 and runs as an ordinary executable (`qifc`). Every pass is a
total, structurally recursive Lean function, and the theorems in `QifProof/` are about those very
functions. Scalars are exact elements of the cyclotomic field ℚ(ζ₈), so even simulation results
are exact.

The canonical example, used throughout this manual, is the **quantum SWITCH** of two dephasing
channels (`examples/switch.qif`):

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

`Dz` measures in the Z basis and re-prepares the outcome (complete Z dephasing); `Dx` is the same
in the X basis. `main` takes a control `c` and a target `x`, binds one instance of each channel,
and inside `embed { … }` (pure, Q-mode code) uses `qif` to build the function
`λy. g (f y)` if the control is `|1⟩` and `λy. f (g y)` if it is `|0⟩`. The result is a
*pending* pair `h ◁ q` of a function and the control. Applying `h` to `x` and then `await`-ing
releases the pair `target ⊗ control`.

### 1.2 Higher-order coherent control: λ_qif

λ_qif is a linear λ-calculus whose types are built from finite-dimensional systems:

$$
P ::= d \mid I \mid P \otimes P \mid P \triangleleft P \mid P \multimap P \qquad (Q := 2).
$$

- $d$ is a qudit of dimension $d$ (the qubit is $Q = 2$), and $I$ is the trivial system.
- $A \otimes B$ is the tensor product.
- $A \triangleleft B$ (read "A before B", the *sequential* connective of BV logic) is a pair
  whose left component may still be waiting for input that depends on the right component's
  causal past. Its only eliminators are the ones that respect this order.
- $A \multimap B$ is a linear function: it consumes its argument exactly once.

The quantum conditional has one typing rule:

$$
\frac{\Delta_0\vdash_Q c:2\qquad \Delta_1\vdash_Q t:P\qquad \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft 2}
$$

The two branches share the *same* linear context $\Delta_1$: whatever resources one branch
uses, the other uses too. The result has type $P \triangleleft 2$: the branch value comes first,
and the control is still attached behind it. Even when $P$ is a function type, the result is a
coherent superposition of the two functions, indexed by the control.

The remaining Q-mode constructs are structural:

| Construct | Type | Meaning |
|---|---|---|
| `await` | $A \triangleleft B \to A \otimes B$, $A$ first-order | release a sequential pair once its left component is a plain value |
| `expose` | $A \multimap (B \triangleleft C) \to (A \multimap B) \triangleleft C$, $C$ first-order | move a first-order tail out of a function |
| `assocL` | $(A \triangleleft B) \triangleleft C \to A \triangleleft (B \triangleleft C)$ | reassociate |
| `assocR` | $A \triangleleft (B \triangleleft C) \to (A \triangleleft B) \triangleleft C$ | reassociate |
| `interch` | $(A \triangleleft C) \otimes (B \triangleleft D) \to (A \otimes B) \triangleleft (C \otimes D)$ | the BV interchange (medial) law |
| `let h ◁ q = M in (N₁ ◁ N₂)` | from $M : A \triangleleft B$ | `h` may be used only in `N₁`, `q` only in `N₂` |
| gates, `inj n N`, casts | | unitary gates; isometric embedding $n \hookrightarrow N$; isomorphisms such as $I \otimes A \cong A$ |

`await` requires its left component to be **first-order** (no $\multimap$): a function that is
still waiting for its argument cannot be released. This is exactly why the SWITCH applies `h x`
*before* `|> await`.

### 1.3 Measurement and classical control: the QC-QC arXiv paper

The QC-QC arXiv paper adds the classical layer:

- `meas : Q ⊸ Bool` measures a qubit in the computational basis;
- `if b then t else e` branches on a `Bool`; its result must be **first-order**;
- `true`, `false`, and kets `|0⟩`, `|1⟩`;
- global definitions (`def D = …`) that can be instantiated any number of times, each
  instantiation being a fresh, independent resource.

Its key construction is the **syntactic dilation**: a C-mode program $M$ with context $\Delta$
and type $A$ is translated into a *pure* λ_qif term

$$
\Delta^\sharp,\;\vec\alpha:2,\;\vec\zeta:(2\multimap I) \vdash_Q M^\sharp:A^\sharp ,
$$

where $\sharp$ replaces `Bool` by a qubit, each $\alpha$ is an *environment input* prepared in
$|1\rangle$, and each $\zeta$ is an *environment sink*: a function into $I$ that swallows a qubit.
A measurement becomes a CNOT into a fresh $\alpha$ followed by sending the copy into a fresh
$\zeta$; tracing out the sinks at the end recovers the measured channel. The semantics is
preserved in the sense

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   [V(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha)V^\dagger]\right),
$$

with $V$ the compiled isometry and $s$, $r$ the encoding and read-out of `Bool`s. In Qif this is
the theorem `Qif.cpm_eq_dilate` (dilation) combined with `Qif.adequacy` (compilation); see
[§6.9](#69-adequacy).

### 1.4 Types, modes and ports

Qif checks every term in one of two **modes**:

| Mode | Judgement | Available | Not available |
|---|---|---|---|
| **Q** (quantum, pure) | `Δ ⊢_Q M : P` | λ_qif: λ, application, `⊗`, `◁`, `let h ◁ q`, `qif`, `await`, `expose`, `assocL`, `assocR`, `interch`, gates, kets, `inj` | `Bool`, `meas`, `true`/`false`, classical `if`, instantiating globals |
| **C** (classical control) | `Γ ; Δ ⊢_C M : A` | λ, application, `⊗`, `let`, `meas`, `Bool`, `if`, globals, gates, kets, `inj`, `embed { … }` | `◁`-pairs, `let h ◁ q`, `qif`, the postfix operators |

`embed { M }` checks `M` in Q-mode and returns its value to C-mode. A C-mode variable can be used
inside `embed` only if its type is **Bool-free**; a measuring channel `f : Q ⊸ Q` is Bool-free
and can therefore be used coherently inside `qif`, even though its implementation measures.

The surface types are

$$
A ::= Q \mid \mathsf{Bool} \mid I \mid \mathsf{qudit}\ n \mid A \otimes A \mid A \triangleleft A \mid A \multimap A .
$$

A type is **first-order** (FO) when it contains no $\multimap$. Internally, the Lean type `Ty` has
constructors `one` ($I$), `bit` (`Bool`), `qudit d`, `tensor`, `seq` ($\triangleleft$) and
`arr` ($\multimap$); `Q = qudit 2` and `sink = Q ⊸ I`.

**Ports.** The circuit interpretation assigns to each type a list of *positive* ports $T^+$
(wires flowing out of a value) and *negative* ports $T^-$ (wires flowing into it):

| $T$ | $T^+$ | $T^-$ |
|---|---|---|
| $d$ | $[d]$ | $[\,]$ |
| `Bool` | $[2]$ | $[\,]$ |
| $I$ | $[\,]$ | $[\,]$ |
| $A \otimes B$, $A \triangleleft B$ | $A^+ \mathbin{+\!\!+} B^+$ | $A^- \mathbin{+\!\!+} B^-$ |
| $A \multimap B$ | $A^- \mathbin{+\!\!+} B^+$ | $A^+ \mathbin{+\!\!+} B^-$ |

A derivation of $\Gamma \vdash A$ compiles to a circuit with inputs $\Gamma^+ A^-$ and outputs
$\Gamma^- A^+$ (Lean: `inputs Γ a = ctxPorts true Γ ++ a.ports false`,
`outputs Γ a = ctxPorts false Γ ++ a.ports true`). A function value therefore has its argument as
an *input* wire and its result as an *output* wire, and a sink $\zeta : Q \multimap I$ has no
positive port and one negative port: in the context it is a physical **output** wire. This is
why environment sinks need no "discard" gate in the middle of a pure circuit.

When a function-typed value is consumed by a *cut* (an application, or a `let` that binds a
function), its negative ports become **pending**: the producer's circuit expects input on wires
that the consumer has not yet produced. The compiler closes such pending wires with a fixed
macro (§4.5); proving that this is always legal is the heart of the verification
([§6.7](#67-the-causal-logical-relation)).

### 1.5 Why environment IDs are shared across coherent branches

A measuring channel used inside a coherent branch leaves a *record* in the environment. When the
same channel instance occurs in both branches of a `qif`, the two branches must write its record
to the **same** environment wire. Qif guarantees this by issuing environment IDs per *binding*
(per channel instance), never per call or per execution step.

The SWITCH shows why this matters. Write the Kraus operators of the two dephasers as

$$
F_i = |i\rangle\langle i| ,\qquad G_j = |j_\pm\rangle\langle j_\pm| \qquad (|0_\pm\rangle = |+\rangle,\ |1_\pm\rangle = |-\rangle).
$$

In the default dialect the `then` branch (control $|1\rangle$) runs $f$ first and then $g$; the
`else` branch (control $|0\rangle$) runs $g$ first. With records stored per channel, the SWITCH
has Kraus operators (control written first)

$$
K_{ij}=|0\rangle\langle0|\otimes F_iG_j+ |1\rangle\langle1|\otimes G_jF_i .
$$

On input $|+\rangle_c|0\rangle_x$, the probability that the control is found in $|+\rangle$ is

$$
P(+) = \sum_{i,j}\Big\|\big(\langle+|_c\otimes I\big)K_{ij}|+\rangle|0\rangle\Big\|^2
= \tfrac14\sum_{i,j}\big\|F_iG_j|0\rangle + G_jF_i|0\rangle\big\|^2
= \tfrac14\Big(1 + 1 + 2\,\mathrm{Re}\sum_{i,j}\langle F_iG_j0,\,G_jF_i0\rangle\Big).
$$

Only $i = 0$ contributes to the interference sum, each $j$ giving $\tfrac14$, so the sum is
$\tfrac12$ and

$$
P(+) = \tfrac14\,(2 + 1) = \tfrac34 .
$$

Now suppose that in one branch the records were stored by *execution order* ("first channel
called writes slot 1"). Then the branch-$|1\rangle$ operator is paired with the wrong record
index, $K'_{ij} = |0\rangle\langle0|\otimes F_iG_j + |1\rangle\langle1|\otimes G_iF_j$. Each
branch is still a valid channel and the whole map is still trace preserving, but the interference
sum $\sum_{i,j}\langle F_iG_j0, G_iF_j0\rangle$ is now $\tfrac14 - \tfrac14 = 0$, so

$$
P'(+) = \tfrac14\,(2 + 0) = \tfrac12 .
$$

No normalisation check can detect the difference; only the bookkeeping of environment IDs does.
In Qif:

- dilation allocates environment positions **positionally**: each premise gets a fresh block,
  each instantiation of a global gets its own block, and a variable bound once and used in both
  arms of a `mux` refers to the same positions in both arms (`Qif/Dilate.lean`);
- simplification substitutes *positionally* and never renumbers environment wires
  (`Qif/Simplify.lean`);
- the Lean kernel checks both numbers on the compiled SWITCH:
  `Qif.Examples.SwitchTest.simp_plus` ($3/4$) and `Qif.Examples.SwitchTest.simp_swapped`
  ($1/2$ after exchanging the two dephasers' sink blocks in the control-$|0\rangle$ branch), and
  likewise `raw_plus` / `raw_swapped` for the unsimplified pipeline.

You can see the sharing in the generated circuit ([§5.3](#53-reading-the-openqasm-3-output)): in
both arms, the dephaser `g = Dx` writes to the environment qubits `q[0]`–`q[2]` and `f = Dz` to
`q[3]`–`q[5]`, regardless of which one runs first.

### 1.6 What is proved, in one paragraph

For every well-typed program, the compiled circuit is unitary; on a zero work register it acts as
the program's denotation and returns the work register to zero (`Qif.compile_spec`); the same
holds after simplification (`Qif.compile_simplify_denote`); the CPM (density-matrix) semantics of
every C-mode program equals the traced, $|1\rangle$-prepared reading of the compiled dilation
(`Qif.adequacy`, `Qif.adequacy_simplify`); the flat qubit circuit equals the structured circuit
up to qubit relabelling (`Qif.lower_denote_eq`); and the abstract machine that performs the
compilation step by step is deterministic, makes progress, terminates and computes `compile`
(`Qif.Machine.*`). The proofs use no `sorry`, no custom axiom and no `native_decide`; the axiom
audit in `QifProof/Audit.lean` checks this at every build. Details in [§6](#6-formal-verification-and-proof-guide).

---

## 2 Installation, build and quickstart

### 2.1 Requirements

| Component | Version | Notes |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | any recent | installs the toolchain pinned in `lean-toolchain` |
| Lean 4 / Lake | **4.36.0** (`leanprover/lean4:v4.36.0`) | no external Lean packages (no Mathlib) |
| Python 3.10+ and NumPy | optional | only for the independent cross-check `python/qcqc_bridge.py` |

> On macOS 27, `lake exe smoke` failed with a dyld error under Lean 4.19.0; the toolchain was
> raised to 4.36.0 to fix it.

### 2.2 Building

```sh
git clone <repository> qif-lean
cd qif-lean
lake build
```

`lake build` builds the default targets declared in `lakefile.toml`: the libraries `Qif` (the
compiler) and `QifProof` (the proofs, tests and axiom audit), and the executables `smoke`
(root `Main.lean`) and `qifc` (root `Cli.lean`). Building `QifProof` re-checks every proof,
every kernel-evaluated test (`decide +kernel`) and every axiom-audit guard; a regression in any of
them makes the build fail.

### 2.3 Smoke test

```sh
lake exe smoke
```

The smoke test runs the hand-built SWITCH through both pipelines and the 16-case regression
suite. Expected output:

```text
mux + apply: [2, 2] -> [2, 2]
environment sink: [] -> [2]
applyChosen: closures = 1 -> 0 after simplify, work = 4 -> 4, records = 200 (explicit splits: 200)
SWITCH dilate → compile: closures = 3, records = 7583, work = 64 -> 64, env = 6 α / 6 ζ
  clean = true, Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
SWITCH dilate → simplify → compile: closures = 0, records = 952, work = 1 -> 1, env = 6 α / 6 ζ
  clean = true, Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
  higher-order beta: compile = true, simplify+compile = true, closures 1 -> 0
  injection 2 to 3: compile = true, simplify+compile = true, closures 0 -> 0
  cast and unit: compile = true, simplify+compile = true, closures 0 -> 0
  cast below arrow: compile = true, simplify+compile = true, closures 0 -> 0
  function-valued SWITCH: compile = true, simplify+compile = true, closures 1 -> 0
  open SWITCH / 16 inputs: compile = true, simplify+compile = true, closures 0 -> 0
  SWITCH / two pending ports: compile = true, simplify+compile = true, closures 2 -> 0
  relative phase: compile = true, simplify+compile = true, closures 0 -> 0
  unequal branch work: compile = true, simplify+compile = true, closures 0 -> 0
  higher-order padded arms: compile = true, simplify+compile = true, closures 1 -> 0
  expose with memory: compile = true, simplify+compile = true, closures 1 -> 1
  assoc / await: compile = true, simplify+compile = true, closures 0 -> 0
  interchange: compile = true, simplify+compile = true, closures 0 -> 0
  nested arrow: compile = true, simplify+compile = true, closures 2 -> 0
  rectangular function cut: compile = true, simplify+compile = true, closures 1 -> 0
  mux + apply: compile = true, simplify+compile = true, closures 1 -> 0
  negative control (SWITCH, wrong order) rejected: true
regressions: all pass (16 cases × 2 pipelines)
```

### 2.4 Compiling your first program

```sh
lake exe qifc examples/switch.qif                 # OpenQASM 3 on standard output
lake exe qifc examples/switch.qif --emit stats    # size statistics
lake exe qifc examples/switch.qif --emit sim      # exact Choi matrix and P(+)
lake exe qifc examples/switch.qif --emit viz      # text circuit diagram
```

`--emit stats` prints:

```text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile
closures    : 0
IR records  : 976
work        : 1 → 1
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
```

The full command-line reference is in [§5.1](#51-the-qifc-command-line-reference).

### 2.5 The independent Python cross-check

```sh
python3 python/qcqc_bridge.py
```

`python/qcqc_bridge.py` is a hand dilation of the SWITCH, compiled by the NumPy prototype
`python/qif_machine.py`, and compared against Kraus operators built independently. It is not part
of the trusted path; it is a floating-point sanity check of the same construction. Output:

```text
Compiler transitions: 167
Closed leaf dimensions: [2, 2, 2]
Gate records including permutations: 934
Compiler transitions: 231
Closed leaf dimensions: []
Gate records including permutations: 44
compiled      Choi max error = 1.22e-15   P(+) = 0.75000000
simplified    Choi max error = 2.47e-32   P(+) = 0.75000000
new bases     Choi max error = 2.66e-15   P(+) = 0.75000000
wrong order   Choi max error = 0.25   P(+) = 0.50000000
```

The last line is the deliberately corrupted environment bookkeeping of
[§1.5](#15-why-environment-ids-are-shared-across-coherent-branches).

---

## 3 Surface language reference

A `.qif` file is UTF-8 text. Every construct has a Unicode spelling and an ASCII spelling, and the
two can be mixed freely; `examples/switch.qif` and `examples/switch_ascii.qif` elaborate to the
same derivation (checked by `Qif.Frontend.Test.switch_ascii_same`).

### 3.1 Lexical structure

| Token | Unicode | ASCII |
|---|---|---|
| lambda | `λ` | `\` or `fun` |
| tensor | `⊗` | `*` |
| sequence | `◁` | `<\|` |
| linear arrow | `⊸` | `-o` |
| basis states | `\|0⟩`, `\|1⟩` | `\|0>`, `\|1>` |
| lambda body separator | `.` | `=>` |
| pipe (postfix application) | `\|>` | `\|>` |
| punctuation | `( ) { } . = :` | same |
| dialect directive | `#dialect` | same |

- **Identifiers** start with an ASCII letter, `_`, or a Greek small letter other than `λ`, and
  continue with those characters, digits, `'` and subscript digits `₀`–`₉` (so `u'`, `α₁`, `ψ`
  are identifiers).
- **Natural numbers** are decimal (`2`, `16`).
- **Comments** run from `--` to the end of the line.
- **Positions** in error messages are `line:column`, both 1-based, counted in Unicode code
  points.

Keywords: `def let in if then else qif embed meas true false fun await expose assocL assocR
interch inj`. Type keywords: `Q`, `Bool`, `I`, `qudit`.

### 3.2 Program structure

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
```

- An optional `#dialect` directive comes first (comments may precede it). It selects the
  `then`-branch convention (§3.8). The command-line flag `--dialect` overrides it.
- A program is a sequence of definitions. Definitions are checked in order; each may use the
  earlier ones. Every definition is **closed** (it may refer to earlier globals, gates and `I`,
  but has no free local variables) and is checked in C-mode.
- The entry point is `def main`. A program without it is rejected (`NoMain`). Defining a name
  twice is rejected (`DuplicateDef`).
- A type annotation `def f : T = …` is optional; types are inferred by unification. A binder whose
  type cannot be determined must be annotated (`AmbiguousType`).

### 3.3 Grammar

```text
type    ::= tprod (('⊸' | '-o') type)?
tprod   ::= tatom (('⊗' | '*' | '◁' | '<|') tprod)?          -- right-associative
tatom   ::= 'Q' | 'Bool' | 'I' | 'qudit' NAT | NAT | '(' type ')'

term    ::= term1 ('|>' postop)*                              -- '|>' has the lowest precedence
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1                -- classical (C-mode)
          | 'qif' term 'then' term 'else' term1               -- quantum (Q-mode)
          | postop term1                                      -- prefix form, e.g. 'await t'
          | atom+                                             -- application
postop  ::= 'await' | 'expose' | 'assocL' | 'assocR' | 'interch'
atom    ::= IDENT | 'meas' | 'true' | 'false' | KET | 'inj' NAT NAT | 'embed' '{' term '}'
          | '(' ')' | '(' term ')' | '(' term ':' type ')'
          | '(' term ('⊗' term)+ ')' | '(' term ('◁' term)+ ')'   -- right-nested tuples
letpat  ::= IDENT '◁' IDENT | '(' IDENT '◁' IDENT ')' | IDENT (':' type)? | patatom
patatom ::= IDENT | '(' ')' | '(' pat (':' type)? ')'
pat     ::= patatom ('⊗' pat)?                                 -- right-associative
```

Precedence and associativity:

- In types, `⊗` and `◁` are right-associative and bind tighter than `⊸`, which is also
  right-associative: `Q ⊗ Q ⊸ Q ⊗ Q` is `(Q ⊗ Q) ⊸ (Q ⊗ Q)`.
- Application is left-associative juxtaposition: `H (d (H u))`.
- `|>` has the **lowest** precedence of all: `let h ◁ q = M in (h x ◁ q) |> await` means
  `(let h ◁ q = M in (h x ◁ q)) |> await`, and `qif c then t else e |> await` awaits the
  whole `qif`.
- Tuples are right-nested: `(a ⊗ b ⊗ c)` is `(a ⊗ (b ⊗ c))`.

### 3.4 Types

| Surface type | Meaning | Ports $(T^+ / T^-)$ |
|---|---|---|
| `Q` | qubit, the same as `2` and `qudit 2` | $[2]$ / $[\,]$ |
| `qudit n`, `n` | qudit of dimension `n ≥ 1` (`qudit 0` is rejected) | $[n]$ / $[\,]$ |
| `Bool` | classical bit (C-mode only); dilated to a qubit | $[2]$ / $[\,]$ |
| `I` | trivial system (unit), value `()` | $[\,]$ / $[\,]$ |
| `A ⊗ B` | tensor pair | concatenation |
| `A ◁ B` | sequential pair (Q-mode values only) | concatenation |
| `A ⊸ B` | linear function | $A^- B^+$ / $A^+ B^-$ |

- **First-order (FO)**: no `⊸` anywhere in the type.
- **Bool-free (quantum)**: no `Bool` anywhere. Only Bool-free C-mode variables can be used inside
  `embed`.

### 3.5 Modes and `embed`

Every top-level definition is checked in C-mode. `embed { M }` checks `M` in Q-mode:

- variables bound in C-mode may be used inside `embed` only if their type is Bool-free
  (`BoolInQMode` otherwise);
- globals cannot be **instantiated** inside `embed` (`GlobalInQMode`): bind them outside first,
  `let f = Dz in embed { … f … }`;
- `meas`, `true`, `false` and the classical `if` are rejected inside `embed` (`MeasInQMode`,
  `BoolInQMode`);
- conversely, the Q-only constructs (`◁`-pairs, `let h ◁ q`, `qif`, the postfix operators) are
  rejected in C-mode with `QOnlyInCMode`: "… is a Q-mode construct; write it inside embed { … }".

Gates, `I`, kets and `inj` can be written in both modes; in C-mode the elaborator wraps them in an
implicit `embed` (the printer then shows, for example, `embed { X } |1⟩`).

### 3.6 Terms

#### Variables and name resolution

An identifier is resolved in this order: local variables (innermost first), then global
definitions, then gate names, then `I`. Unknown names are `UnboundVar` errors.

#### Functions and patterns

```text
λx. M                 λ(x : Q). M            λ(c ⊗ x). M          λ((a : Q) ⊗ (b : Q)). M
\x. M                 fun x => M             λx y. M              -- several binders
```

A pattern `(p ⊗ q)` destructures a tensor pair; `()` matches the unit. `λx y. M` is
`λx. λy. M`.

#### Application

`f x` applies `f` to `x`. Applying a function-valued expression is a **cut** in the circuit
sense: if the function type has negative ports (a higher-order argument or result), the cut
creates pending wires that the compiler later closes (§4.5).

#### `let`

```text
let x = M in N          -- elaborated as (λx. N) M
let (a ⊗ b) = M in N    -- tensor pattern
let () = M in N         -- consume a unit
let x : T = M in N      -- annotated
```

A `let` with a variable pattern is elaborated as a β-redex `(λx. N) M`. The simplifier removes
such redexes; without simplification, a `let` that binds a function is a higher-order cut and
costs a closure (this is why `examples/switch.qif --no-simplify` reports 4 closures, see
[§4.7](#47-sizes-of-the-running-example)).

#### Pairs

`(M ⊗ N)` builds a tensor pair in either mode. `(M ◁ N)` builds a sequential pair (Q-mode only).

#### `let h ◁ q` (Q-mode)

```text
let h ◁ q = M in (N₁ ◁ N₂)
```

`M : A ◁ B` is destructured into `h : A` and `q : B`. The body must literally be a `◁`-pair;
`h` may be used only in `N₁` and `q` only in `N₂` (`SeqBinderMisuse` otherwise). This is the
only way to work *under* a pending control.

#### Quantum conditional `qif` (Q-mode)

```text
qif c then T else E           -- c : Q, T and E : P, result P ◁ Q (dialects new and lics)
```

Both branches must have the same type and consume exactly the same linear variables
(`BranchResourceMismatch` otherwise). Which branch is selected by `|1⟩` depends on the dialect
(§3.8). In the `qcqc` dialect the result is `Q ⊗ P` and must be first-order.

#### Classical conditional `if` (C-mode)

```text
if b then T else E            -- b : Bool, T and E : A with A first-order
```

The result must be first-order (`HigherOrderCif` otherwise; use `qif` for higher-order control).
Both branches must consume the same linear variables.

#### Measurement and classical values (C-mode)

`meas : Q ⊸ Bool` measures in the computational basis. `true`, `false : Bool`.

#### Kets

`|0⟩`, `|1⟩ : Q` in both modes. In Q-mode, `|0⟩` is `inj 1 2 (cast ())` (the embedding of the
trivial system into the first basis state) and `|1⟩` is `X |0⟩`.

#### Gates and `I`

| Name | Type | Matrix |
|---|---|---|
| `X`, `Y`, `Z` | `Q ⊸ Q` | Pauli |
| `H` | `Q ⊸ Q` | Hadamard |
| `S`, `Sdg` | `Q ⊸ Q` | phase $\mathrm{diag}(1, i)$ and its adjoint |
| `T`, `Tdg` | `Q ⊸ Q` | $\mathrm{diag}(1, \omega)$, $\omega = e^{i\pi/4}$, and its adjoint |
| `CX`, `CZ`, `SWAP` | `Q ⊗ Q ⊸ Q ⊗ Q` | controlled-X (control first), controlled-Z, swap |
| `CCX` | `Q ⊗ (Q ⊗ Q) ⊸ Q ⊗ (Q ⊗ Q)` | Toffoli |
| `I` | `Q ⊸ Q` | identity, elaborated as `λy. y` |

The internal gate set also contains a qudit shift `xd`, which is not available in the surface
language.

#### Injections

`inj n N : qudit n ⊸ qudit N` (requires `0 < n ≤ N`) embeds an `n`-level system into the first
`n` levels of an `N`-level system. It is an isometry, compiled with work registers (§4.5).
Wires whose dimension is not a power of two can be compiled and simulated, but cannot be lowered
to qubits (§4.6).

#### Postfix structural operators (Q-mode)

`M |> await`, `M |> expose`, `M |> assocL`, `M |> assocR`, `M |> interch`, or in prefix form
`await M`, etc. Their types are listed in [§1.2](#12-higher-order-coherent-control-λ_qif).
`await` needs a first-order left component; `expose` needs a first-order tail
(`PrematureAwait` otherwise).

#### Type annotations

`(M : T)` anywhere; `λ(x : T). …`; `let x : T = … in …`; `def f : T = …`.

### 3.7 Linearity

Every variable is linear: it must be used **exactly once** (`LinearUnused`, `LinearDuplicate`).
There is no copying of quantum data. Globals are the only reusable names; each use of a global
is a fresh instance with its own environment wires.

In `qif` and `if`, both branches must use the same set of linear variables. Resources are
compared by unique binding IDs and types, not by syntactic order: the two branches may mention
them in different orders (`Qif.Frontend.Test.branch_order_irrelevant`).

### 3.8 Dialects and the `then`-branch convention

The internal representation of a quantum conditional is `mux(c, arm₀, arm₁) : P ◁ Q`, where
`arm₀` is selected by `|0⟩` and `arm₁` by `|1⟩`. The two source papers disagree on what `then`
means, so the dialect is an explicit choice, never inferred from types.

| Dialect | Select with | `qif c then t else e` elaborates to | Result type | Restriction |
|---|---|---|---|---|
| `new` (default) | `#dialect new` or `--dialect new` | `mux(c, e, t)`: `then` is `\|1⟩` (as in the QC-QC arXiv paper) | `P ◁ Q` | none |
| `lics` | `#dialect lics` or `--dialect lics` | `mux(c, t, e)`: `then` is `\|0⟩` (as in the LICS paper) | `P ◁ Q` | none |
| `qcqc` | `#dialect qcqc` or `--dialect qcqc` | `swap(await(mux(c, e, t)))` | `Q ⊗ P` (control first) | `P` first-order (`DialectError`) |

Resolution: the `--dialect` flag if given, else the file's `#dialect` directive, else `new`.
The classical `if` is the same in all dialects (`then` is `true`).

`examples/switch_lics.qif` is the SWITCH in the `lics` dialect with the two branches written in
the other order; it elaborates to the same derivation as `examples/switch.qif`
(`Qif.Frontend.Test.dialect_directive_lics`), while forcing `--dialect new` on it gives a
different derivation (`dialect_override`). On a single `qif`, `lics` on a source equals `new`
on the source with mirrored branches (`dialect_lics_new_mirror`). `examples/qcqc_choose.qif`
shows the `qcqc` form:

```text
#dialect qcqc
def main = λ(c ⊗ x). embed { qif c then X x else H x }
```

`--emit ir` shows its elaboration, with the swap made explicit:

```text
-- elaborated program
def main : (Q ⊗ Q) ⊸ Q ⊗ Q :=
  (λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in embed { (let (x3 ⊗ x4) = (mux(x1, (H x2), (X x2)) |> await) in (x4 ⊗ x3)) }))
```

### 3.9 How elaboration builds derivations

Elaboration runs two passes over the parsed program (`Qif/Frontend/Elab.lean`):

1. **Inference.** Name resolution, fresh binder IDs, mode checking, first-order unification of
   types with metavariables, linear usage sets, branch-resource equality, the shape of
   `let h ◁ q`, and the dialect's arm order.
2. **Construction.** An intrinsically typed `Term m Γ a` is built. Contexts are kept in a
   canonical order (decreasing binder ID), so a freshly bound variable is always at the head;
   context **splits** (`Split Γ Γ₁ Γ₂`, which variables go to which premise) are computed as
   merges of sorted lists, and **exchanges** are synthesised where needed. Both arms of a `qif`
   receive literally the same ordered context. The side conditions (first-order `await`,
   `expose` and `if`, Bool-free `embed`, first-order `qcqc` `qif`) are checked again here.

The user never writes splits or exchanges; the elaborator synthesises them all.

### 3.10 Errors

Errors are reported on standard error as `error: LINE:COL: Kind: message`, and `qifc` exits with
status 1. The kinds are:

| Kind | Cause |
|---|---|
| `ParseError` | syntax error |
| `UnboundVar` | unknown identifier |
| `LinearUnused` | a linear variable is never used |
| `LinearDuplicate` | a linear variable is used twice |
| `BranchResourceMismatch` | the branches of `qif`/`if` consume different variables |
| `PrematureAwait` | `await`/`expose` on a component that is not first-order |
| `BoolInQMode` | a `Bool`, `true`/`false` or classical `if` inside `embed` |
| `MeasInQMode` | `meas` inside `embed` |
| `GlobalInQMode` | instantiating a global inside `embed` |
| `QOnlyInCMode` | a Q-mode construct outside `embed` |
| `HigherOrderCif` | a classical `if` with a higher-order result |
| `SeqBinderMisuse` | misuse of the binders of `let h ◁ q`, or a body that is not a `◁`-pair |
| `TypeMismatch` | unification failure ("…: expected T, but got U") or a malformed type |
| `AmbiguousType` | a binder whose type cannot be inferred ("add a type annotation") |
| `DialectError` | unknown dialect, or a higher-order `qif` in the `qcqc` dialect |
| `DuplicateDef` | a name defined twice |
| `NoMain` | "the program has no `def main`" |
| `InternalError` | an internal invariant failed (should not happen) |

#### The rejected examples in `examples/bad/`

Each file below is rejected; the message shown is the real output of
`lake exe qifc examples/bad/FILE.qif`.

**`premature_await.qif`**

```text
-- PrematureAwait: the left component of qif c then X else I has type Q ⊸ Q (not first-order).
def main = λc. embed { await (qif c then X else I) }
```

```text
error: 2:24: PrematureAwait: await needs a first-order left component, but it has type Q ⊸ Q: a pending function cannot be awaited; apply it first, e.g. let h ◁ q = … in (h x ◁ q) |> await
```

**`branch_mismatch.qif`** (the SWITCH with `g` missing from the `else` branch)

```text
    let h ◁ q =
      qif c then (λy. g (f y)) else (λy. f y)
```

```text
error: 10:7: BranchResourceMismatch: the branches of qif must consume exactly the same linear variables: the then branch uses {g : Q ⊸ Q (bound at 7:7), f : Q ⊸ Q (bound at 6:7)}, the else branch uses {f : Q ⊸ Q (bound at 6:7)}
```

**`unused.qif`**

```text
def main = λ(x ⊗ y). x
```

```text
error: 2:18: LinearUnused: linear variable 'y' (bound at 2:18) is never used; every linear variable must be used exactly once
```

**`duplicate.qif`**

```text
def main = λx. embed { CX (x ⊗ x) }
```

```text
error: 2:32: LinearDuplicate: linear variable 'x' (bound at 2:13) is used more than once (first use at 2:28, second use at 2:32); linear variables are used exactly once
```

**`bool_in_embed.qif`**

```text
def main = λu. let b = meas u in embed { b }
```

```text
error: 2:42: BoolInQMode: variable 'b' : Bool (bound at 2:20) has a classical (Bool) type and cannot be used inside embed { … }; only Bool-free values can enter Q-mode
```

**`meas_in_embed.qif`**

```text
def main = λu. embed { meas u }
```

```text
error: 2:24: MeasInQMode: meas is a C-mode operation and cannot be used inside embed { … }; measure outside the embed and bind the result
```

**`higher_order_cif.qif`**

```text
def main = λu. if meas u then X else H
```

```text
error: 2:16: HigherOrderCif: the classical if must have a first-order result (QC-QC arXiv paper), but its branches have type Q ⊸ Q; use qif inside embed { … } for higher-order control
```

**`seq_binder.qif`**

```text
def main = λc. embed { let h ◁ q = qif c then X else H in (q ◁ h) }
```

```text
error: 2:60: SeqBinderMisuse: 'q' is bound by the right of ◁ in let h ◁ q and may only be used in the right component of the body
```

**`qcqc_higher_order.qif`**

```text
#dialect qcqc
def main = λc. embed { qif c then X else H }
```

```text
error: 3:24: DialectError: in the qcqc dialect (the QC-QC arXiv paper) qif must have a first-order result, but its branches have type Q ⊸ Q; use #dialect new or #dialect lics for higher-order qif
```

#### Other rejections covered by the test suite

`QifProof/Test/Frontend.lean` checks, in the kernel, that each of these programs is rejected
with the stated kind:

| Program | Kind |
|---|---|
| `def main = λx. y` | `UnboundVar` ("unknown identifier 'y'") |
| `def main = λ(x ⊗ y). embed { X (x ⊗ y) }` | `TypeMismatch` |
| `def main = λx x` | `ParseError` |
| `def main = λx. x` | `AmbiguousType` ("add a type annotation, e.g. λ(x : Q). …") |
| `def f = H` | `NoMain` |
| `def D = H` then `def main = λx. embed { D x }` | `GlobalInQMode` ("bind it outside first, e.g. let y = D in …") |
| `def main = λc. qif c then X else H` | `QOnlyInCMode` |
| `def main = embed { (λy. (X y ◁ I)) \|> expose }` | `PrematureAwait` (the tail `Q ⊸ Q` is not first-order) |
| `def main = λ(c ⊗ x). embed { let h ◁ q = qif c then X else H in (h x ⊗ q) }` | `SeqBinderMisuse` (body is not a `◁`-pair) |

### 3.11 Example gallery

| File | Program | Type |
|---|---|---|
| `examples/switch.qif` | the SWITCH of a Z- and an X-dephaser (default dialect) | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_ascii.qif` | the same, in ASCII syntax | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_lics.qif` | the same, in the `lics` dialect | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/choose_gate.qif` | coherently choose `X` (control `\|1⟩`) or `H` (control `\|0⟩`) | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/qcqc_choose.qif` | first-order `qif` in the `qcqc` dialect | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/dephase.qif` | measure and re-prepare: `λu. if meas u then \|1⟩ else \|0⟩` | `Q ⊸ Q` |
| `examples/bell.qif` | `embed { CX (H \|0⟩ ⊗ \|0⟩) }` | `Q ⊗ Q` |

The ASCII form of the SWITCH:

```text
def Dz : Q -o Q = \u. if meas u then |1> else X |1>
def Dx : Q -o Q = fun u => let d = Dz in H (d (H u))

def main : Q * Q -o Q * Q = fun (c * x) =>
  let f = Dz in
  let g = Dx in
  embed {
    let h <| q =
      qif c then (\y. g (f y)) else (\y. f (g y))
    in (h x <| q)
    |> await
  }
```

---

## 4 Compiler architecture and passes

### 4.1 Overview

```text
 .qif source
   │  Qif/Frontend/{Lexer,Parser,Elab}.lean          Pass 1: elaboration
   ▼
 Program { globals, main : Term .c [] a }            C-mode derivation
   │  Qif/Dilate.lean                                Pass 2: dilation
   ▼
 Γ♯, α⃗ : Q, ζ⃗ : Q ⊸ I ⊢_Q M♯ : a♯                    pure Q-mode derivation
   │  Qif/Simplify.lean  (optional, --no-simplify)   Pass 3: simplification
   ▼
 same type, fewer higher-order cuts
   │  Qif/Compile.lean, Qif/Circuit/*.lean           Pass 4: compilation
   ▼
 Compiled Γ a = { r, s, circ : Circuit (Γ⁺ a⁻ ++ [r]) (Γ⁻ a⁺ ++ [s]) }
   │  Qif/Circuit/Lower.lean                         Pass 5: flat lowering
   ▼
 FlatCircuit (multi-controlled qubit gates)
   │  Qif/Qasm.lean, Qif/Viz.lean (printers)        OpenQASM 3 / OpenQASM 2 / diagrams
   ▼
 output
```

The passes are bundled in `Qif/Compiler.lean`: `Passes` (the three term passes),
`pipeline opts t` (dilate, optionally simplify, compile), the `Artifact` record (`nIn`, `nOut`,
`body`, `compiled`) and `Program.compile`. Every pass is total and structurally recursive, so the
Lean kernel can evaluate the whole pipeline (this is how the tests in `QifProof/Test/` run).

### 4.2 Pass 1: elaboration

Input: source text. Output: `Program` with `globals`, `ctx = []`, `ty` and
`main : Term .c [] ty`, or a structured error. Entry point `Qif.Frontend.elabProgram`.

The intrinsic syntax `Term m Γ a` (`Qif/Syntax.lean`) is indexed by the mode, the context and the
type; a term that exists is well typed. Context management is explicit data:

- `Split Γ Γ₁ Γ₂` says how the variables of `Γ` are distributed between two premises,
  preserving order;
- `Exchange Γ Γ'` is a permutation of the context, kept as data (not a proof) so that exchanges
  of wires of the same type remain visible at run time;
- the two arms of a `mux` share one context.

Constructors, by mode:

| Common | Q-mode only | C-mode only |
|---|---|---|
| `var`, `unit`, `exch`, `lam`, `app`, `pair`, `letUnit`, `letPair` | `gate`, `inj`, `cast`, `seq`, `letSeq`, `awaitQ`, `expose`, `assocL`, `assocR`, `interch`, `mux` | `embed`, `meas`, `bconst`, `ket`, `cif`, `glob` |

Section [3.9](#39-how-elaboration-builds-derivations) describes the two-phase algorithm that
synthesises splits and exchanges automatically.

### 4.3 Pass 2: syntactic dilation

`Qif.dilate : Term .c Γ a → Dilated Γ a` produces

$$
\Gamma^\sharp,\ \alpha_1 \dots \alpha_{n_{\rm In}} : 2,\ \zeta_1 \dots \zeta_{n_{\rm Out}} : 2 \multimap I \ \vdash_Q\ M^\sharp : a^\sharp
$$

with the environment context `env nIn nOut` = all α's, then all ζ's. The α's are environment
inputs prepared in $|1\rangle$; the ζ's are environment sinks, physical output wires that are
traced out at the end and are never checked for cleanliness.

Freshness is **positional**: each premise's environment is a new block of positions, blocks are
concatenated left to right in premise order, and no counter is needed. Consequences:

- each instantiation of a global (`glob`) gets its own block;
- a linear variable bound once and used in both arms of a `mux` refers to the same positions in
  both arms.

The translation rules:

| C-mode construct | Dilation | α / ζ used |
|---|---|---|
| `meas` | `λu. let v ⊗ e = CX (u ⊗ α) in (ζ e ; v)`: the original wire is the Bool; the copy (complemented, since α = $\|1\rangle$) goes to a fresh sink | 1 / 1 |
| `true`, `\|1⟩` | `α` | 1 / 0 |
| `false`, `\|0⟩` | `X α` | 1 / 0 |
| `if b then M₁ else M₀` (first-order) | `let a ⊗ c = awaitQ (mux b♯ M₀' M₁') in (ζ_D c ; a)` | union of both arms, balancing sinks, control sink ζ_D |
| `glob D` | a fresh copy of `D`'s dilation | `D`'s own block |
| `embed M` | `M` unchanged | none |

Here `(ζ e ; v)` abbreviates `let () = ζ e in v`. For the classical `if`, both arms receive the
same context: the union of both arms' environments plus a block of
$z = \max(n_1 - m_1, n_0 - m_0)$ balancing sinks. Arm $b$ routes the *other* arm's α's into the
other arm's sinks and the balancing sinks, and fills its remaining sinks with the constant
$|0\rangle$ = `inj 1 2 (cast ())`. The control is then sent to a fresh last sink ζ_D, so no
interference between the arms survives: this is exactly a classical branch. (Quantum `qif` is
never padded this way.)

`examples/dephase.qif` (`λu. if meas u then |1⟩ else |0⟩`) dilates to a body with 3 α's and 3
ζ's; `--emit ir` shows it (`?` marks the environment variables, which have no source name):

```text
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q). (let (x1 ⊗ x2) = (mux((let (x1 ⊗ x2) = (CX (x0 ⊗ ?)) in (let () = (? x2) in x1)), (let () = (let () = (? ?) in ()) in (X ?)), (let () = (let () = (? ?) in ()) in ?)) |> await) in (let () = (? x2) in x1)))
```

Theorems: `Qif.dilate_typed`, `Qif.dilate_quantum` (the output is Bool-free everywhere),
`Qif.cpm_eq_dilate` (semantic correctness, [§6.9](#69-adequacy)).

### 4.4 Pass 3: simplification

`Qif.simplify budget : Term .q Γ a → Term .q Γ a` applies three rewrite rules:

| Rule | Rewrite |
|---|---|
| R1 (mux push) | `let h ◁ q = mux(c, t, e) in (h x ◁ q)` $\to$ `mux(c, t x, e x)` |
| R2 (β) | `(λx. M) N` $\to$ `M[N/x]` |
| R3 (pair β) | `let (x ⊗ y) = (M ⊗ N) in P` $\to$ `P[M/x, N/y]` |

R1 is sound because restricting both sides to the block of each control basis state gives the
same application, so the linear maps agree on superpositions too. Its side conditions hold
by construction in the intrinsic syntax: the two arm applications use the very same resources
`x` (mux arms share their context), and `q` is returned unchanged.

The pass is a bottom-up traversal, repeated at most 8 times while candidate redexes remain;
within a pass, generated subtrees are not revisited, except for one β-step on each of the two arm
applications produced by R1. A rewrite is kept only if the result has at most `budget` nodes
(default 4096, `--budget N`); otherwise the original subtree stays and is compiled by an ordinary
cut. Hence correctness and progress never depend on the optimisation.

Substitution `substAt` is **positional and linear**: the replaced variable is located by a
`Split`, and the environment wires (α, ζ) of the substituted term are free variables that are
never renumbered. Inside a `mux`, a variable of the shared context is replaced in both arms by
the same term with the same resulting context.

For the SWITCH, simplification removes all higher-order cuts: the body
`let h ◁ q = mux(c, λy. g (f y), λy. f (g y)) in (h x ◁ q) |> await` becomes
`mux(c, g (f x), f (g x)) |> await` and then, after inlining the bound dephasers, a first-order
term. For `examples/choose_gate.qif`:

```text
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in (mux(x1, (H x2), (X x2)) |> await)))
-- compiled circuit: 70 records, work 1 → 1
```

Theorems: `Qif.denoteQ_simplify` (the pure semantics is preserved for every budget),
`Qif.sem_simplify`, `Qif.simplify_ctx`.

### 4.5 Pass 4: compilation

#### The value invariant

A compiled value of $\Gamma \vdash A$ is

```lean
structure Compiled (Γ : Ctx) (a : Ty) where
  r : Nat        -- packed work input dimension
  s : Nat        -- packed work output dimension
  circ : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s])
```

a unitary $C : \Gamma^+ A^- R \to \Gamma^- A^+ S$ satisfying (tex eq. 1)

$$
C(\psi \otimes |0\rangle_R) = V\psi \otimes |0\rangle_S ,
$$

where $V$ is the denotation $\llbracket t\rrbracket_Q$. The work register is a single packed
wire on each side; $R$ and $S$ may differ (for `inj n N`, $R = N$ and $S = n$).

#### The circuit IR

`Qif/Circuit/Basic.lean` defines `Circuit xs ys` between port lists:

| Constructor | Meaning |
|---|---|
| `id xs` | identity |
| `gate g` | a primitive gate (`x y z h s sdg t tdg cx cz swap ccx`, qudit shift `xd`) |
| `bswap xs ys` | exchange two adjacent blocks of wires |
| `regroup xs ys` | re-split wires with the same total dimension (big-endian) |
| `c₁ ⨾ c₂` (`comp`) | sequential composition |
| `par c₁ c₂` | parallel composition |
| `mux a₀ a₁` | controlled choice; the **control is the last wire** |
| `adjoint c` | the inverse circuit |

Derived forms include `ctrl`, `muxGate`, `closeFirst` and `closeAll`. The record count
(`Circuit.records`) counts each `gate` and each `bswap` as one record; `id` and `regroup` count
zero.

#### The compile strategy

`Qif.compile` follows the fixed left-to-right post-order of `docs/qif-machine.tex` (premises left
to right; `mux`: control, arm 0, arm 1):

| Rule | Circuit |
|---|---|
| `var` | routing |
| `unit` | empty |
| `gate` | the gate |
| `inj n N` | a unitary on $n \cdot N$ with $R = N$, $S = n$ |
| `cast` | `regroup` |
| `lam`, `exch`, `awaitQ`, `expose`, `assocL`, `assocR`, `interch` | routing before and after the premise |
| `pair`, `seq`, `letUnit` | parallel composition, work $r_1 r_2$ |
| `mux` | control first, both arms padded to the `lcm` of their work dimensions, `Circuit.mux` with the control last |
| cuts `app`, `letPair`, `letSeq` | connect all positive ports of the cut formula $T$ by composition (producer first), then close the pending negative leaves $T^-$ one at a time, in leaf order |

The number of closures of a term is `Term.closures`: the sum of $|T^-|$ over its cuts.

#### Closing a pending wire: the macro and Lemma 1

After composition, a cut leaves a unitary $U : (w, \text{data}) \to (w, \text{data}')$ whose first
wire $w$ is pending: its output must be fed back into its input. `Circuit.closeFirst U` closes it
with two borrowed registers $s, t$ of shape $w$ (tex eq. 4):

$$
U_{\text{data},s}\ ;\ U^\dagger_{\text{data},t}\ ;\ \mathrm{SWAP}_{s,t}\ ;\ U_{\text{data},t}
$$

interleaved with block-swap routing:

| Step | Circuit | Layout after |
|---|---|---|
| 0 | input | `data s t` |
| 1 | `bswap data [w,w]` | `s t data` |
| 2 | `id ⊗ bswap [w] data` | `s data t` |
| 3 | `U ⊗ id` | `s data' t` |
| 4 | `id ⊗ bswap data' [w]` | `s t data'` |
| 5 | `id ⊗ U†` | `s t data` |
| 6 | `SWAP ⊗ id` | `s t data` (contents of `s`, `t` exchanged) |
| 7 | `id ⊗ U` | `s t data'` |
| 8 | `bswap [w,w] data'` | `data' s t` |

**Lemma 1** (`Qif.Circuit.closeFirst_denote`): if $U$ is *non-signalling* from the closed input
to the closed output, i.e. (tex eq. 3, `Mat.NonSignal`)

$$
\forall a,\ \exists b_a:\quad U^\dagger (a \otimes I)\, U = I \otimes b_a ,
$$

then

$$
\llbracket \mathtt{closeFirst}\ U\rrbracket = \Big(\textstyle\sum_i U_{ii}\Big) \otimes I_s \otimes I_t ,
$$

where $\sum_i U_{ii}$ is the partial trace `Mat.ptrace1` over the closed wire, and it is unitary
(`closeFirst_ptrace1_unitary`). The borrowed registers come back unchanged, so they join the work
register. `closeAll` iterates `closeFirst` over the pending leaves; the legality of every step
(`ClosesLegal`) is what the causal fundamental lemma proves for every derivation
([§6.7](#67-the-causal-logical-relation)).

#### The abstract machine

`Qif/Machine.lean` implements the same strategy as a small-step machine with configurations

- `⟨eval D, K⟩`: evaluate the derivation `D`;
- `⟨ret v, K⟩`: a circuit value returns to the stack;
- `⟨build r v⃗, K⟩`: all children of a rule instance are done;
- `⟨link U w⃗, K⟩`: a cut whose positive ports are connected, with pending leaves `w⃗` still to
  close (one `closeFirst` per step).

Its cost (`Machine.cost`) is the tex cost: a leaf takes 1 step; a rule with $k > 0$ children takes
$k + 2$ plus its children's costs; a cut adds $|T^-| + 1$. The theorems
`Machine.step_deterministic`, `Machine.progress`, `Machine.terminates` and
`Machine.run_eq_compile` are described in [§6.8](#68-the-abstract-machine).
`QifProof/Test/MachineExample.lean` traces the machine on `(λf. f x) G` with `G = T`: one closure,
whose flat circuit is `T q1; T† q1; T q0`.

### 4.6 Pass 5: flat lowering and OpenQASM

`Qif.lower : Circuit xs ys → Except String FlatCircuit` turns a structured circuit into a list of
multi-controlled qubit gates.

- A wire of dimension $2^k$ is $k$ qubits, most significant first (big-endian); a wire of
  dimension 1 has no qubit. Any other dimension, and the qudit shift `xd`, is reported as an
  error ("lowering failed").
- `id`, `regroup` and `bswap` emit **no gate**: they only relabel qubits.
- `comp` concatenates; `par` lowers its halves on disjoint qubits.
- `adjoint` lowers backwards, replacing each gate by its adjoint.
- `mux a₀ a₁` (control qubit `q`) emits arm 0 with an extra **negative** control on `q`, then arm
  1 with an extra **positive** control. Because relabellings are free, the two arms may end in
  different layouts $o_0 \neq o_1$; arm 0 is then followed by `fixup o₀ o₁`, SWAPs that are also
  negatively controlled on `q`, moving arm 0's result into layout $o_1$.

A `FlatCircuit` records `nQubits`, the gate list, the physical qubits of the input wires
(`inputs`, always `0 … n−1`) and of the output wires (`outputs`, a permutation). Each `FlatGate`
is a `QGate` (`x y z h s sdg t tdg cx cz swap ccx`), a list of controls with polarity, and
target qubits.

Correctness: `Qif.lower_denote_eq` (if `lower c = .ok f` then
$\llbracket f\rrbracket = P_{\rm out}\,\llbracket c\rrbracket\,P_{\rm in}^\dagger$).

The OpenQASM printers in `Qif/Qasm.lean` and the diagram printers in `Qif/Viz.lean` are small
trusted pretty-printers on top of the flat circuit (§5.3–§5.8); the input-state simulator of
`Qif/Simulate.lean` is driver code on top of the verified simulator (§5.10).

### 4.7 Sizes of the running example

| Pipeline | Closures | IR records | Work $R \to S$ | Environment | Flat circuit |
|---|---:|---:|---|---|---|
| `examples/switch.qif` (dilate → simplify → compile) | 0 | 976 | 1 → 1 | 6 α / 6 ζ | 8 qubits, 18 gates (6 swaps), ≤ 2 controls |
| `examples/switch.qif --no-simplify` (dilate → compile) | 4 | 13304 | 256 → 256 | 6 α / 6 ζ | 16 qubits, 198 gates (84 swaps), ≤ 1 control |
| hand-built `switchSimp` (`lake exe smoke`) | 0 | 952 | 1 → 1 | 6 α / 6 ζ | 8 qubits, 18 gates (6 swaps), ≤ 2 controls |
| hand-built `switchRaw` (`lake exe smoke`) | 3 | 7583 | 64 → 64 | 6 α / 6 ζ | 14 qubits, 108 gates (66 swaps), ≤ 1 control |

The surface program has one more closure than the hand-built term without simplification,
because the elaborated `main` binds its pair argument and the two channels with `let`s, which are
cuts (`Qif.Frontend.Test.switch_closures`: 4 unsimplified, 0 simplified). Each closure borrows two
qubits, hence the work register $2^{2 \cdot 4} = 256$. The flat sizes of the hand-built terms are
checked by `QifProof/Test/Lower.lean`.

---

## 5 Circuit synthesis, assembly, visualisation and simulation

### 5.1 The `qifc` command-line reference

`lake exe qifc --help` prints the synopsis:

```text
usage: qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
            [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N]
            [--out FILE] (FILE.qif | --example switch)
  --dialect D     surface dialect (default: the file's #dialect directive, else new)
  --no-simplify   skip the β/mux simplification pass
  --budget N      simplification budget (default 4096)
  --emit TARGET   what to print (default qasm3):
      ir      elaborated program and compiled Q-mode body
      flat    flat qubit circuit: assembly-like listing with the role of every qubit
      qasm3   OpenQASM 3.0 (stdgates.inc), with documented wire roles and prog aliases
      qasm2   OpenQASM 2.0 (qelib1.inc), exact decompositions of the controlled gates
      viz     Unicode circuit diagram (one row per qubit, one column per gate)
      svg     standalone SVG circuit diagram (save it with --out FILE.svg)
      stats   size statistics
      sim     exact simulation over Q(zeta8): without --input, cleanliness of the work
              register and the Choi matrix; with --input, the output state on that input
  --input SPEC    (sim) program input state: one character per program-input qubit, in
                  the order of the prog input wires (big-endian): 0 -> |0>, 1 -> |1>,
                  + -> |+>, - -> |->; or #k for basis state k of the whole program-input
                  register (e.g. for qudit inputs).  Environment inputs alpha are |1>, the
                  work register |0>, environment sinks zeta are traced out.
  --width N       (viz) maximum line width in characters (default 100); long circuits are
                  wrapped into panels
  --out FILE      write the output to FILE instead of standard output
  --example NAME  compile a built-in example instead of a file (available: switch)
  --help          show this message
Wire roles: prog = program input/output, alpha = environment input prepared in |1>,
zeta = environment sink (traced out, never measured), work = clean ancilla (|0> in and out).
```

Run it through Lake as `lake exe qifc ARGS…`. Options may appear in any order.

| Option | Default | Meaning |
|---|---|---|
| `FILE.qif` | | the source file (exactly one input) |
| `--example switch` | | use the built-in copy of `examples/switch.qif` instead of a file |
| `--dialect new\|qcqc\|lics` | the file's `#dialect`, else `new` | surface dialect; overrides the directive (§3.8) |
| `--no-simplify` | simplify on | skip Pass 3 (the β/mux simplification) |
| `--budget N` | `4096` | size budget of the simplifier |
| `--emit ir` | | the elaborated program, the Q-mode body after dilation (and simplification), its closure count, and the circuit size (§5.7) |
| `--emit flat` | | the flat qubit circuit as an assembly-like listing with the role of every qubit (§5.5) |
| `--emit qasm3` | **default** | OpenQASM 3.0 with `ctrl @` / `negctrl @` modifiers, documented wire roles and `prog` aliases (§5.3) |
| `--emit qasm2` | | OpenQASM 2.0 over `qelib1.inc`, with exact decompositions (§5.4) |
| `--emit viz` | | a Unicode text diagram of the flat circuit (§5.8) |
| `--emit svg` | | a standalone SVG drawing of the flat circuit (§5.8) |
| `--emit stats` | | size statistics (§5.6) |
| `--emit sim` | | exact simulation: work-register cleanliness and the Choi matrix (§5.9) |
| `--input SPEC` | | with `--emit sim`: the output state on one program input (§5.10) |
| `--width N` | `100` | with `--emit viz`: maximum line width in characters; longer circuits are wrapped into panels |
| `--out FILE` | standard output | write the output to `FILE` instead of standard output |
| `--help` | | print the synopsis above |

Exit status: `0` on success; `1` on a compile error (`error: LINE:COL: Kind: message`) or a
lowering error (`error: lowering failed: …`); `2` on a command-line error, in which case the usage
text is printed to standard error.

Output goes to standard output unless `--out FILE` is given, for example
`lake exe qifc examples/switch.qif --emit svg --out switch.svg` (the command then reports
`wrote switch.svg`).

### 5.2 Wire layout and roles

Every wire of a compiled program has one of four roles, written in this manual as
**`[prog | α | ζ | work]`**:

| Role | Tag in the output | Meaning |
|---|---|---|
| `prog` | `prog` | program wires: parameters of `main` on the input side, named after the source when known (`c`, `x` for the SWITCH; otherwise `arg`, `arg.0`, `arg.1`, …), its result on the output side (`ret`, `ret.0`, …), and context variables `x0, x1, …` for open terms |
| `α` | `alpha` | environment inputs, prepared in $\|1\rangle$ (`reset; x`) |
| `ζ` | `zeta` | environment sinks, discarded at the end (traced out); never measured or checked |
| `work` | `work` | the packed work register, prepared in $\|0\rangle$; the verified `compile_spec` guarantees it is returned to $\|0\rangle$ |

The wire **order** follows the compiled artifact:

- inputs: $\Gamma^{\sharp+}$, then $\alpha_1 \dots \alpha_{n_{\rm In}}$, then $a^{\sharp-}$, then the work register $[r]$;
- outputs: $\Gamma^{\sharp-}$, then $\zeta_1 \dots \zeta_{n_{\rm Out}}$, then $a^{\sharp+}$, then the work register $[s]$.

`main` is closed ($\Gamma = [\,]$), so for a program of type $A \multimap B$ the inputs are
`α | arg | work` and the outputs are `ζ | ret | work`. Physical qubits are numbered in input
order; the output layout says which physical qubit carries each output wire after the circuit.
A multi-qubit wire is big-endian. A wire of dimension 1 (for example a work register of size 1)
has no qubit and is listed as `(no qubit)`.

For the SWITCH: `q[0]`–`q[5]` are α₀…α₅, `q[6]` is the parameter `c` (the control) and `q[7]`
is the parameter `x` (the target); at the end the result `ret.0` (target) is on `q[2]`, `ret.1`
(control) on `q[6]`, the same physical qubit as the input `c`, and the six sinks are on
`q[0], q[1], q[5], q[3], q[4], q[7]`. The parameter names are recovered from the source by
`Qif/ParamNames.lean` and are used by every printer (`--emit stats` lists them as
`parameters  : c, x`).

### 5.3 Reading the OpenQASM 3 output

`lake exe qifc examples/switch.qif` (or `--emit qasm3`) prints:

```text
OPENQASM 3.0;
include "stdgates.inc";

// Generated by qifc, the Qif compiler, from its verified flat lowering (Qif.lower_denote_eq).
// source: examples/switch.qif
// program type: (Q ⊗ Q) ⊸ Q ⊗ Q
// pipeline: dilate → simplify → compile → lower
// 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate.
//
// Wire roles (all qubits live in the register q; a multi-qubit wire is big-endian):
//   prog   program wires: prepare the input state on the prog inputs and read the
//          result from the prog outputs (aliases prog_in_* / prog_out_* below).
//   alpha  environment inputs: prepared in |1> (reset, then x).
//   zeta   environment sinks: discarded at the end (traced out); never measured.
//
// Input layout:
//   q[0]        alpha0  alpha: environment input, prepared in |1>
//   q[1]        alpha1  alpha: environment input, prepared in |1>
//   q[2]        alpha2  alpha: environment input, prepared in |1>
//   q[3]        alpha3  alpha: environment input, prepared in |1>
//   q[4]        alpha4  alpha: environment input, prepared in |1>
//   q[5]        alpha5  alpha: environment input, prepared in |1>
//   q[6]        c       prog input
//   q[7]        x       prog input
//   (no qubit)  work    work: clean ancilla, initialized to |0>
// Output layout:
//   q[0]        zeta0  zeta: environment sink, discarded (traced out), never measured
//   q[1]        zeta1  zeta: environment sink, discarded (traced out), never measured
//   q[5]        zeta2  zeta: environment sink, discarded (traced out), never measured
//   q[3]        zeta3  zeta: environment sink, discarded (traced out), never measured
//   q[4]        zeta4  zeta: environment sink, discarded (traced out), never measured
//   q[7]        zeta5  zeta: environment sink, discarded (traced out), never measured
//   q[2]        ret.0  prog output
//   q[6]        ret.1  prog output
//   (no qubit)  work   work: returned to |0> (verified compile_spec)

qubit[8] q;

// Named views of the program wires (aliases of q; the gates below address q).
let prog_in_c = q[6];
let prog_in_x = q[7];
let prog_out_ret_0 = q[2];
let prog_out_ret_1 = q[6];

// alpha: environment inputs, prepared in |1>.
reset q[0];
x q[0];
reset q[1];
x q[1];
reset q[2];
x q[2];
reset q[3];
x q[3];
reset q[4];
x q[4];
reset q[5];
x q[5];

// prog inputs: prepare the program input state here, on prog_in_c = q[6], prog_in_x = q[7].

// Gates (18), in execution order:
negctrl @ h q[6], q[7];
negctrl @ cx q[6], q[7], q[0];
negctrl @ negctrl @ x q[6], q[7], q[1];
negctrl @ negctrl @ swap q[6], q[7], q[2], q[1];
negctrl @ h q[6], q[2];
negctrl @ cx q[6], q[2], q[3];
negctrl @ negctrl @ x q[6], q[2], q[4];
negctrl @ negctrl @ swap q[6], q[2], q[5], q[4];
negctrl @ swap q[6], q[7], q[5];
negctrl @ swap q[6], q[2], q[7];
ctrl @ cx q[6], q[7], q[3];
ctrl @ negctrl @ x q[6], q[7], q[4];
ctrl @ negctrl @ swap q[6], q[7], q[5], q[4];
ctrl @ h q[6], q[5];
ctrl @ cx q[6], q[5], q[0];
ctrl @ negctrl @ x q[6], q[5], q[1];
ctrl @ negctrl @ swap q[6], q[5], q[2], q[1];
ctrl @ h q[6], q[2];

// End of circuit.
// prog output ret.0: prog_out_ret_0 = q[2]
// prog output ret.1: prog_out_ret_1 = q[6]
// zeta sinks q[0], q[1], q[5], q[3], q[4], q[7]: discarded (traced out); never measured or checked.
// To sample the result, measure the prog outputs, e.g. `bit r = measure prog_out_ret_0;`.
```

How to read it:

- **Modifiers.** `ctrl @ G a, b…` applies `G` to the targets when control `a` is $|1\rangle$;
  `negctrl @ G a, b…` when it is $|0\rangle$. Modifiers stack: `negctrl @ negctrl @ x q[6], q[7], q[1]`
  flips `q[1]` when both `q[6]` and `q[7]` are $|0\rangle$. Controls are listed first, then the
  gate's own operands (for `cx`, its control and target; for `swap`, the two swapped qubits).
- **The two arms.** Gates 1–10 are controlled negatively on the control qubit `q[6]`: they are
  arm 0 of the outer `mux`, i.e. the `else` branch `λy. f (g y)`. Gates 11–18 are controlled
  positively on `q[6]`: arm 1, the `then` branch `λy. g (f y)`.
- **The dephasers.** Each dephaser compiles to four gates. In arm 0, `g = Dx` runs first:
  `h` on the target, `cx` copying the measured bit into α₀ (`q[0]`), and a classical `if`
  realised as a doubly controlled `x` and a doubly controlled `swap` on α₁, α₂; then `h`
  again. `f = Dz` follows on α₃–α₅. In arm 1, `f = Dz` runs first on α₃–α₅ and `g = Dx` second
  on α₀–α₂. **Each channel instance uses the same environment qubits in both arms**: this is the
  sharing of [§1.5](#15-why-environment-ids-are-shared-across-coherent-branches), visible in the
  gate list.
- **Fix-up swaps.** Gates 9 and 10 (`negctrl @ swap q[6], q[7], q[5]` and
  `negctrl @ swap q[6], q[2], q[7]`) are the `fixup` of the lowering: they move arm 0's result
  into the qubit layout in which arm 1 ends, so that both arms leave the result on the same
  qubits.
- **Using the circuit.** Prepare the program inputs on `q[6]` (`prog_in_c`, control) and
  `q[7]` (`prog_in_x`, target), run the gates, read the outputs from `q[2]` (`prog_out_ret_0`,
  target) and `q[6]` (`prog_out_ret_1`, control), and ignore (trace out) the ζ qubits. Never measure or post-select the ζ qubits: they hold the
  environment of the measurements, and conditioning on them would change the channel.

The SWITCH needs no work qubits after simplification. A program with `inj` or kets in Q-mode
uses the work register; for `examples/bell.qif` (`embed { CX (H |0⟩ ⊗ |0⟩) }`) the two kets
come from two work qubits, which are prepared in $|0\rangle$ (`reset`) and become the program
outputs: `h q[0]; cx q[0], q[1];`.

### 5.4 OpenQASM 2 output

`--emit qasm2` targets OpenQASM 2.0 with `include "qelib1.inc";`. Every flat gate is decomposed
**exactly** (no approximation, no global-phase drift) into `cx cy cz ch ccx cu1 ry`, with `x`
conjugation for negative controls. A triply controlled X uses one clean ancilla `anc[0]`, declared
only when needed and returned to $|0\rangle$.

| Extra controls on the flat gate | Supported gates |
|---|---|
| none | every gate |
| 1 | `x y z h s sdg t tdg cx cz swap ccx` |
| 2 | `x y z h s sdg t tdg cx cz swap` |
| 3 | `x z` |

Any other combination is reported as an error that suggests `--emit qasm3`. The header and the
layout comments are the same as for OpenQASM 3. For the SWITCH the first arm begins:

```text
qreg q[8];
// Clean ancilla for triply controlled X: starts and ends in |0>.
qreg anc[1];
reset anc[0];
…
// Gates (18 flat gates, decomposed into qelib1.inc):
x q[6];
ch q[6], q[7];
ccx q[6], q[7], q[0];
x q[7];
ccx q[6], q[7], q[1];
cx q[1], q[2];
ccx q[6], q[7], anc[0];
ccx q[2], anc[0], q[1];
ccx q[6], q[7], anc[0];
cx q[1], q[2];
x q[7];
…
```

Here `x q[6]; … x q[6];` conjugates the negative control, `ch` is the controlled Hadamard, and the
doubly controlled swap `negctrl @ negctrl @ swap q[6], q[7], q[2], q[1]` becomes
`cx q[1], q[2]` / controlled-controlled-controlled X via `anc[0]` / `cx q[1], q[2]`.

### 5.5 The flat circuit listing

`--emit flat` prints the verified `FlatCircuit` directly:

```text
; source: examples/switch.qif
; program type: (Q ⊗ Q) ⊸ Q ⊗ Q
; pipeline: dilate → simplify → compile → lower
flat circuit: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
inputs  [0, 1, 2, 3, 4, 5, 6, 7]
outputs [0, 1, 5, 3, 4, 7, 2, 6]
; input qubits (wire order; a multi-qubit wire is big-endian):
;   q0  alpha0  alpha, prepared |1>
;   q1  alpha1  alpha, prepared |1>
;   q2  alpha2  alpha, prepared |1>
;   q3  alpha3  alpha, prepared |1>
;   q4  alpha4  alpha, prepared |1>
;   q5  alpha5  alpha, prepared |1>
;   q6  c       prog input
;   q7  x       prog input
; output qubits:
;   q0  zeta0  zeta, traced out (never measured)
;   q1  zeta1  zeta, traced out (never measured)
;   q5  zeta2  zeta, traced out (never measured)
;   q3  zeta3  zeta, traced out (never measured)
;   q4  zeta4  zeta, traced out (never measured)
;   q7  zeta5  zeta, traced out (never measured)
;   q2  ret.0  prog output
;   q6  ret.1  prog output
; gates, in execution order (ctrl = control on |1>, negctrl = control on |0>):
 1  negctrl(q6) h q7
 2  negctrl(q6) cx q7 q0
 3  negctrl(q6) negctrl(q7) x q1
 4  negctrl(q6) negctrl(q7) swap q2 q1
 5  negctrl(q6) h q2
 6  negctrl(q6) cx q2 q3
 7  negctrl(q6) negctrl(q2) x q4
 8  negctrl(q6) negctrl(q2) swap q5 q4
 9  negctrl(q6) swap q7 q5
10  negctrl(q6) swap q2 q7
11  ctrl(q6) cx q7 q3
12  ctrl(q6) negctrl(q7) x q4
13  ctrl(q6) negctrl(q7) swap q5 q4
14  ctrl(q6) h q5
15  ctrl(q6) cx q5 q0
16  ctrl(q6) negctrl(q5) x q1
17  ctrl(q6) negctrl(q5) swap q2 q1
18  ctrl(q6) h q2
```

- Lines starting with `;` are comments: the source, the type, the pipeline, and the role of every
  input and output qubit.
- `inputs [i₀, i₁, …]`: the physical qubit of each input qubit, in input-wire order (always the
  identity).
- `outputs [o₀, o₁, …]`: the physical qubit of each output qubit, in output-wire order
  (`ζ₀…ζ₅`, `ret.0`, `ret.1` here).
- Each gate line is a gate number, `ctrl(qa)`/`negctrl(qb)` prefixes, the gate name, and its
  target qubits.

This listing is the object of `Qif.lower_denote_eq`: its matrix is the structured circuit's
matrix conjugated by the placement permutations.

### 5.6 Statistics

`--emit stats` fields:

| Field | Meaning |
|---|---|
| `type` | the type of `main` |
| `parameters` | the source names of `main`'s parameters (`c, x` for the SWITCH) |
| `pipeline` | `dilate → simplify → compile` or `dilate → compile` |
| `closures` | `Term.closures` of the Q-mode body: the number of negative-port closures (`closeFirst` macros) |
| `IR records` | gates plus block swaps in the structured circuit |
| `work` | packed work dimensions $R \to S$ |
| `environment` | the numbers of α inputs and ζ sinks |
| `flat` | qubits, gates, swaps and the maximum number of controls of the flat circuit, or `not lowerable (…)` |
| `controls` | histogram `(number of controls, gate count)` |

### 5.7 The IR listing

`--emit ir` prints the elaborated program (`-- elaborated program`), the entry point, the Q-mode
body after dilation (and simplification) with its closure count, and the size of the compiled
circuit. Binders are printed `x0, x1, …`; unnamed environment variables print as `?`; a quantum
conditional prints as `mux(c, arm₀, arm₁)` in the internal arm order (arm 0 = control
$|0\rangle$). For the SWITCH:

```text
-- elaborated program
def Dz : Q ⊸ Q :=
  (λ(x0 : Q). (if (meas x0) then |1⟩ else (embed { X } |1⟩)))
def Dx : Q ⊸ Q :=
  (λ(x0 : Q). ((λ(x1 : Q ⊸ Q). (embed { H } (x1 (embed { H } x0)))) Dz))
def main : (Q ⊗ Q) ⊸ Q ⊗ Q :=
  (λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in ((λ(x3 : Q ⊸ Q). ((λ(x4 : Q ⊸ Q). embed { ((let x5 ◁ x6 = mux(x1, (λ(x5 : Q). (x3 (x4 x5))), (λ(x5 : Q). (x4 (x3 x5)))) in ((x5 x2) ◁ x6)) |> await) }) Dx)) Dz)))
-- entry: main : (Q ⊗ Q) ⊸ Q ⊗ Q
-- Q-mode body (dilate → simplify), 0 closure(s)
(λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in (mux(x1, (let (x3 ⊗ x4) = (mux(… long first-order body …
-- compiled circuit: 976 records, work 1 → 1
```

(The Q-mode body is a single long line; it is abbreviated here.) Note how the `let`s became
β-redexes `(λx3. …) Dz`, how the `else` branch `λy. f (g y)` is arm 0 of the `mux`, and how the
gates used in C-mode are wrapped in `embed { … }`.

### 5.8 The circuit visualiser

`--emit viz` draws the flat circuit as a Unicode text diagram (`Viz.text` in `Qif/Viz.lean`):
one row per physical qubit, one column per gate, time flowing left to right. Each row is labelled
on the left with its qubit number and its role at the **input** (`α0 |1⟩`, `prog c`, …) and on
the right with its role at the **output** (`ζ0 (traced)`, `prog ret.0`, …); because the lowering
relabels qubits for free, the two labels of a row can differ. The symbols are:

| Symbol | Meaning |
|---|---|
| `●` | control active on $\|1\rangle$ (positive control) |
| `○` | control active on $\|0\rangle$ (negative control) |
| `⊕` | X target of a controlled gate (an uncontrolled X is drawn `[X]`) |
| `[H]` `[Y]` `[Z]` `[S]` `[S†]` `[T]` `[T†]` | a boxed single-qubit gate on its target |
| `×` `×` | the two ends of a SWAP |
| `│` | joins the qubits of one gate |
| `┼` | that vertical line crossing a wire the gate does not touch |
| `»` `«` | a panel break (see `--width` below) |

```sh
lake exe qifc examples/switch.qif --emit viz
```

Output for the SWITCH:

```text
Qif circuit diagram: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
source: examples/switch.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–18 of 18
q0  α0 |1⟩ ───────⊕──────────────────────────────────────────⊕───────────── ζ0 (traced)
                  │                                          │
q1  α1 |1⟩ ───────┼──⊕──×────────────────────────────────────┼──⊕──×─────── ζ1 (traced)
                  │  │  │                                    │  │  │
q2  α2 |1⟩ ───────┼──┼──×──[H]──●──○──○─────×────────────────┼──┼──×──[H]── prog ret.0
                  │  │  │   │   │  │  │     │                │  │  │   │
q3  α3 |1⟩ ───────┼──┼──┼───┼───⊕──┼──┼─────┼──⊕─────────────┼──┼──┼───┼─── ζ3 (traced)
                  │  │  │   │   │  │  │     │  │             │  │  │   │
q4  α4 |1⟩ ───────┼──┼──┼───┼───┼──⊕──×─────┼──┼──⊕──×───────┼──┼──┼───┼─── ζ4 (traced)
                  │  │  │   │   │  │  │     │  │  │  │       │  │  │   │
q5  α5 |1⟩ ───────┼──┼──┼───┼───┼──┼──×──×──┼──┼──┼──×──[H]──●──○──○───┼─── ζ2 (traced)
                  │  │  │   │   │  │  │  │  │  │  │  │   │   │  │  │   │
q6  prog c ───○───○──○──○───○───○──○──○──○──○──●──●──●───●───●──●──●───●─── prog ret.1
              │   │  │  │                │  │  │  │  │
q7  prog x ──[H]──●──○──○────────────────×──×──●──○──○───────────────────── ζ5 (traced)

Legend:
  ●  control, active on |1⟩            ○  control, active on |0⟩
  ⊕  X target of a controlled gate (an uncontrolled X is drawn [X])
  [H] [Y] [Z] [S] [S†] [T] [T†]  single-qubit gate     × ×  SWAP of the two marked wires
  │  joins the qubits of one gate     ┼  that line crossing a wire the gate does not touch
  Left labels: role at the input; right labels: role at the output; » « : panel break.
  A multi-qubit wire is big-endian (label[0] is its most significant qubit).
  prog  program wire: prepare the input state on it / read the result from it
  α     environment input, prepared in |1⟩
  ζ     environment sink, discarded at the end (traced out), never measured
```

Read it together with §5.3: the control `c` on `q6` carries `○` for the ten gates of arm 0 and
`●` for the eight gates of arm 1, and the result leaves on `q2` (`prog ret.0`, target) and `q6`
(`prog ret.1`, control).

Output for `examples/choose_gate.qif` (one negatively controlled `H` and one positively
controlled `X` on the target):

```text
Qif circuit diagram: 2 qubits, 2 gates (0 swaps), at most 1 control(s) per gate
source: examples/choose_gate.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–2 of 2
q0  prog c ───○───●── prog ret.1
              │   │
q1  prog x ──[H]──⊕── prog ret.0

Legend:
  ●  control, active on |1⟩            ○  control, active on |0⟩
  ⊕  X target of a controlled gate (an uncontrolled X is drawn [X])
  [H] [Y] [Z] [S] [S†] [T] [T†]  single-qubit gate     × ×  SWAP of the two marked wires
  │  joins the qubits of one gate     ┼  that line crossing a wire the gate does not touch
  Left labels: role at the input; right labels: role at the output; » « : panel break.
  A multi-qubit wire is big-endian (label[0] is its most significant qubit).
  prog  program wire: prepare the input state on it / read the result from it
```

#### Panels: `--width N`

`--width N` (for `--emit viz` only; default 100 characters) bounds the line width. Gate columns
are packed into **panels** that fit the width; a wire that continues into the next panel ends
with `»` and resumes with `«`. With `--width 60` the SWITCH is split after gate 10, which is
exactly the boundary between the two arms:

```text
gates 1–10 of 18 (panel 1/2)
q0  α0 |1⟩ ───────⊕────────────────────────────»
                  │
q1  α1 |1⟩ ───────┼──⊕──×──────────────────────»
                  │  │  │
q2  α2 |1⟩ ───────┼──┼──×──[H]──●──○──○─────×──»
                  │  │  │   │   │  │  │     │
q3  α3 |1⟩ ───────┼──┼──┼───┼───⊕──┼──┼─────┼──»
                  │  │  │   │   │  │  │     │
q4  α4 |1⟩ ───────┼──┼──┼───┼───┼──⊕──×─────┼──»
                  │  │  │   │   │  │  │     │
q5  α5 |1⟩ ───────┼──┼──┼───┼───┼──┼──×──×──┼──»
                  │  │  │   │   │  │  │  │  │
q6  prog c ───○───○──○──○───○───○──○──○──○──○──»
              │   │  │  │                │  │
q7  prog x ──[H]──●──○──○────────────────×──×──»

gates 11–18 of 18 (panel 2/2)
q0         «───────────────⊕───────────── ζ0 (traced)
                           │
q1         «───────────────┼──⊕──×─────── ζ1 (traced)
                           │  │  │
q2         «───────────────┼──┼──×──[H]── prog ret.0
                           │  │  │   │
q3         «─⊕─────────────┼──┼──┼───┼─── ζ3 (traced)
             │             │  │  │   │
q4         «─┼──⊕──×───────┼──┼──┼───┼─── ζ4 (traced)
             │  │  │       │  │  │   │
q5         «─┼──┼──×──[H]──●──○──○───┼─── ζ2 (traced)
             │  │  │   │   │  │  │   │
q6         «─●──●──●───●───●──●──●───●─── prog ret.1
             │  │  │
q7         «─●──○──○───────────────────── ζ5 (traced)
```

(The header and the legend, identical to the full diagram, are omitted here.)

> **Terminal caveat.** The diagram assumes that every character occupies one column. A terminal
> or font that renders East Asian *ambiguous-width* characters (such as `●`, `○`, `⊕`, `α`, `ζ`)
> as double width will misalign the columns; switch the terminal to single-width ambiguous
> characters, or use the SVG output.

#### SVG

`--emit svg` produces the same drawing as a standalone SVG document (`Viz.svg` in
`Qif/Viz.lean`): grey wires, role labels coloured by role (program blue, α orange, ζ purple),
filled and hollow control dots, `⊕` targets, boxed gates, SWAP crosses, gate numbers above the
columns, and a legend. Write it to a file and open it in any web browser:

```sh
lake exe qifc examples/switch.qif --emit svg --out switch.svg
```

The SWITCH drawing is 167 lines of SVG. Its beginning, up to the first gate (the negatively
controlled `H` on `q7`, drawn as a hollow dot on `q6` joined to a box on `q7`), is:

```xml
<?xml version="1.0" encoding="UTF-8"?>
<svg xmlns="http://www.w3.org/2000/svg" width="1062" height="566" viewBox="0 0 1062 566" font-family="Menlo, Consolas, 'DejaVu Sans Mono', monospace">
<title>Qif circuit diagram</title>
<rect x="0" y="0" width="1062" height="566" fill="#ffffff"/>
<text x="20" y="28" text-anchor="start" dominant-baseline="central" font-size="16" fill="#111827" font-weight="bold">Qif circuit: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate</text>
<text x="20" y="50" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">source: examples/switch.qif</text>
<text x="20" y="70" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">program type: (Q ⊗ Q) ⊸ Q ⊗ Q</text>
<text x="20" y="90" text-anchor="start" dominant-baseline="central" font-size="13" fill="#374151">pipeline: dilate → simplify → compile → lower</text>
<text x="152" y="130" text-anchor="middle" dominant-baseline="central" font-size="10" fill="#9ca3af">1</text>
…
<line x1="110" y1="164" x2="942" y2="164" stroke="#9ca3af" stroke-width="1.2"/>
<text x="20" y="164" text-anchor="start" dominant-baseline="central" font-size="13" fill="#6b7280">q0</text>
<text x="98" y="164" text-anchor="end" dominant-baseline="central" font-size="13" fill="#c2410c">α0 |1⟩</text>
<text x="954" y="164" text-anchor="start" dominant-baseline="central" font-size="13" fill="#7e22ce">ζ0 (traced)</text>
…
<line x1="152" y1="404" x2="152" y2="444" stroke="#111827" stroke-width="1.5"/>
<circle cx="152" cy="404" r="5" fill="#ffffff" stroke="#111827" stroke-width="1.5"/>
<rect x="139" y="431" width="26" height="26" rx="4" fill="#eef2ff" stroke="#1f2937" stroke-width="1.2"/>
<text x="152" y="444" text-anchor="middle" dominant-baseline="central" font-size="14" fill="#111827">H</text>
…
</svg>
```

### 5.9 The exact simulator

#### Exact scalars ℚ(ζ₈)

All simulation is exact. A scalar is an element of the cyclotomic field ℚ(ζ₈), stored as four
rationals:

$$
a + b\,\omega + c\,\omega^2 + d\,\omega^3, \qquad \omega = e^{i\pi/4},\quad \omega^4 = -1 .
$$

Every amplitude produced by the gate set lives here: $i = \omega^2$,
$\sqrt2 = \omega - \omega^3$, $1/\sqrt2 = \tfrac12(\omega - \omega^3)$, and complex conjugation is
$\overline{a + b\omega + c\omega^2 + d\omega^3} = a - d\omega - c\omega^2 - b\omega^3$. The
printer omits zero terms, so `1/2ω + -1/2ω³` is $\tfrac12(\omega - \omega^3) = 1/\sqrt2$, and
`1/2 + 1/4ω + -1/4ω³` is $\tfrac12 + \tfrac{\sqrt2}{4} \approx 0.854$.

#### `--emit sim`

`--emit sim` runs the sparse simulator (`Qif/Sim.lean`, proved equal to the matrix semantics by
`Qif.Sim.run_spec` and `Qif.Sim.apply_eq_denote`) on every system basis input, with α prepared in
$|1\dots1\rangle$ and the work register in $|0\rangle$, and prints:

1. `work register returned clean: true|false`: whether every output column has the work
   register back in $|0\rangle$;
2. the **Choi matrix** of the channel (environment sinks traced out), of size
   $d_{\rm In} d_{\rm Out}$, with entries
   $J[(i,o),(j,o')] = \Phi(|i\rangle\langle j|)[o,o']$ at row $i \cdot d_{\rm Out} + o$ and column
   $j \cdot d_{\rm Out} + o'$; it is unnormalised, so its trace is $d_{\rm In}$ for a
   trace-preserving channel;
3. for programs of type `(Q ⊗ Q) ⊸ Q ⊗ Q` only: the probability that the control (the first
   input qubit, which is the second output qubit) is found in $|+\rangle$ when the input is
   $|+\rangle|0\rangle$.

Input and output basis indices are big-endian over the program wires: for the SWITCH,
$i = 2c + x$ and $o = 2\,t + c$ (outputs are target, control).

```text
work register returned clean: true
Choi matrix (16 × 16), exact entries in ℚ(ζ₈):
  1/2 0 0 0 0 0 0 0 0 1/2 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 1/2 0 0 0 0 0 0 0 0 0 0 1/2 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 1/2 0 0 0 0 0 0 1/2 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 1/2 0 0 0 0 0 0 0 0 1/2
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  1/2 0 0 0 0 0 0 0 0 1/2 0 0 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 1/2 0 0 0 0 0 0 1/2 0 0 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 1/2 0 0 0 0 0 0 0 0 0 0 1/2 0 0
  0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
  0 0 0 0 0 0 1/2 0 0 0 0 0 0 0 0 1/2
P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4
```

Reading the matrix: the diagonal blocks show that each basis input is fully dephased (every
diagonal entry is $\tfrac12$: the target ends up uniformly mixed, the control unchanged); the
off-diagonal entries at, for example, row 0 / column 9 ($i = 0, o = 0$ against $j = 2, o' = 1$)
are the surviving coherence between the two control branches. That coherence is what gives
$P(+) = 3/4$ instead of $1/2$. The same matrix is checked in the kernel against the Choi matrix
built from the Kraus operators $K_{ij}$ (`Qif.Examples.SwitchTest.simp_choi`).

More examples:

```text
$ lake exe qifc examples/bell.qif --emit sim
work register returned clean: true
Choi matrix (4 × 4), exact entries in ℚ(ζ₈):
  1/2 0 0 1/2
  0 0 0 0
  0 0 0 0
  1/2 0 0 1/2

$ lake exe qifc examples/dephase.qif --emit sim
work register returned clean: true
Choi matrix (4 × 4), exact entries in ℚ(ζ₈):
  1 0 0 0
  0 0 0 0
  0 0 0 0
  0 0 0 1
```

For the closed program `bell.qif` ($d_{\rm In} = 1$) the "Choi matrix" is the output state, the
Bell state $\tfrac12(|00\rangle + |11\rangle)(\langle00| + \langle11|)$. For `dephase.qif` it is
the Choi matrix of complete dephasing. For `choose_gate.qif` the last line is
`P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 1/2 + 1/4ω + -1/4ω³`,
i.e. $\tfrac12 + \tfrac{\sqrt2}{4}$.

### 5.10 Simulating a given input: `--emit sim --input SPEC`

With `--input SPEC`, the simulator (`Qif/Simulate.lean`) prepares one specific program input,
runs the synthesized channel with every α in $|1\rangle$ and the work register in $|0\rangle$,
traces out the environment sinks ζ, and prints:

- a header: the program inputs and their qubits, the input state, the environment, the work
  register (and whether it is returned to $|0\rangle$ on every input basis state), and the
  program outputs and their qubits;
- the output density matrix $\rho_{\rm out}$ over the program output wires, with exact entries
  written as $r + p\sqrt2 + i\,(c + s\sqrt2)$ with $r, p, c, s \in \mathbb{Q}$ (this is the same
  field ℚ(ζ₈) = ℚ(√2, i), in a more readable basis), followed by its trace and a Hermiticity
  check;
- the probability $P(z)$ of every computational-basis outcome $z$ of the program outputs, both
  exactly and as a decimal, and their sum;
- for every output qubit, its Z-basis marginals $P(0), P(1)$ and X-basis marginals
  $P(+), P(-)$;
- cross-checks: the same $\rho_{\rm out}$ recomputed from the Choi matrix as
  $\mathrm{Tr}_{\rm in}[(\rho_{\rm in}^{T} \otimes I)\,J]$, and, for programs of type
  `(Q ⊗ Q) ⊸ Q ⊗ Q`, agreement with `Examples.plusProb` (the figure of merit of the kernel-checked
  SWITCH test).

The columns $V|i\rangle$ of the Stinespring isometry come from the same simulator as
`--emit sim`; the input density matrix $\rho_{\rm in}$ is rational, and
$\rho_{\rm out} = \sum_{i,j} \rho_{\rm in}[i,j]\, \mathrm{Tr}_{\zeta,\rm work}(V|i\rangle\langle j|V^\dagger)$.

**SPEC grammar.** `SPEC` describes the state of the program-input register:

- **One character per program-input qubit**, in the big-endian order of the `prog` input wires
  (the $\Gamma^{\sharp+}$ ports first, then the parameters of `main`; this is the order of the
  `prog input` lines of the OpenQASM and flat listings):

  | Character | State |
  |---|---|
  | `0` | $\|0\rangle$ |
  | `1` | $\|1\rangle$ |
  | `+` | $\|+\rangle = (\|0\rangle + \|1\rangle)/\sqrt2$ |
  | `-` (or the Unicode minus `−`) | $\|-\rangle = (\|0\rangle - \|1\rangle)/\sqrt2$ |

- **`#k`**: the computational basis state with index `k` of the whole program-input register
  (big-endian). This is the only form available when a program input is a qudit that is not a
  qubit.
- **The empty string** `""` for programs without program inputs (for example `bell.qif`).

Environment inputs and the work register are always prepared automatically; `SPEC` covers only
the `prog` inputs.

#### The SWITCH on $|+\rangle|0\rangle$

```sh
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : c (q[6]), x (q[7])
input state     : |+⟩ ⊗ |0⟩  (c = |+⟩, x = |0⟩)
environment     : 6 α input(s) prepared in |1⟩; 6 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret.0 (q[2]), ret.1 (q[6], the same physical qubit as input c)

Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/4   1/4   0     0
  |01⟩  1/4   1/4   0     0
  |10⟩  0     0     1/4   0
  |11⟩  0     0     0     1/4
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret.0 ret.1⟩:
  P(|00⟩) = 1/4 ≈ 0.250000
  P(|01⟩) = 1/4 ≈ 0.250000
  P(|10⟩) = 1/4 ≈ 0.250000
  P(|11⟩) = 1/4 ≈ 0.250000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret.0 (q[2]):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 ≈ 0.500000    P(−) = 1/2 ≈ 0.500000
  ret.1 (q[6], the same physical qubit as input c):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 3/4 ≈ 0.750000    P(−) = 1/4 ≈ 0.250000

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
  Examples.plusProb (P(+) of the second output qubit on input |+⟩|0⟩; for the SWITCH this is the control) = 3/4: agrees with P(+) of ret.1 (q[6])
```

How to read it. The control output is `ret.1`, on `q[6]`, the same physical qubit as the input
`c`. Its X-basis marginal is $P(+) = 3/4 = 0.75$: the value derived in
[§1.5](#15-why-environment-ids-are-shared-across-coherent-branches). The value $1/2$ is the
baseline without interference between the two orders, which is what a decohered control, or the
broken environment bookkeeping of §1.5, would give. The target `ret.0` is maximally mixed, and the
only coherence left in $\rho_{\rm out}$ is the $1/4$ between $|00\rangle$ and $|01\rangle$, i.e.
between the two control values when the target is $|0\rangle$.

#### Choosing a gate coherently

The same input for `examples/choose_gate.qif` gives $P(+) = \tfrac12 + \tfrac{\sqrt2}{4} \approx 0.854$
on the control; here there is no environment, and the input and output qubits coincide:

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : c (q[0]), x (q[1])
input state     : |+⟩ ⊗ |0⟩  (c = |+⟩, x = |0⟩)
environment     : 0 α input(s) prepared in |1⟩; 0 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret.0 (q[1], the same physical qubit as input x), ret.1 (q[0], the same physical qubit as input c)

Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/4   0     1/4   √2/4
  |01⟩  0     0     0     0
  |10⟩  1/4   0     1/4   √2/4
  |11⟩  √2/4  0     √2/4  1/2
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret.0 ret.1⟩:
  P(|00⟩) = 1/4 ≈ 0.250000
  P(|01⟩) = 0 ≈ 0.000000
  P(|10⟩) = 1/4 ≈ 0.250000
  P(|11⟩) = 1/2 ≈ 0.500000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret.0 (q[1], the same physical qubit as input x):
    Z basis: P(0) = 1/4 ≈ 0.250000    P(1) = 3/4 ≈ 0.750000
    X basis: P(+) = 3/4 ≈ 0.750000    P(−) = 1/4 ≈ 0.250000
  ret.1 (q[0], the same physical qubit as input c):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 + √2/4 ≈ 0.853553    P(−) = 1/2 - √2/4 ≈ 0.146447

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
  Examples.plusProb (P(+) of the second output qubit on input |+⟩|0⟩; for the SWITCH this is the control) = 1/2 + √2/4: agrees with P(+) of ret.1 (q[0])
```

The output is the pure state $\tfrac1{\sqrt2}(|{+}\rangle_t|0\rangle_c + |1\rangle_t|1\rangle_c)$, written
in the basis $|t\,c\rangle$; the entries $\sqrt2/4$ are its coherences.

#### A dephaser on $|+\rangle$

The measuring channel destroys the coherence of $|+\rangle$ and leaves the maximally mixed state:

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : u (q[3])
input state     : |+⟩  (u = |+⟩)
environment     : 3 α input(s) prepared in |1⟩; 3 ζ sink(s) traced out (never measured)
work register   : dimension 1 → 1, starts in |0⟩; returned to |0⟩ on every input basis state: true
program outputs : ret (q[2])

Output state ρ_out of the program wires (2 × 2, basis |ret⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
       |0⟩  |1⟩
  |0⟩  1/2  0
  |1⟩  0    1/2
trace ρ_out = 1 ≈ 1.000000    Hermitian: true

Computational-basis outcome probabilities P(z), z = |ret⟩:
  P(|0⟩) = 1/2 ≈ 0.500000
  P(|1⟩) = 1/2 ≈ 0.500000
  sum of P(z) = 1 ≈ 1.000000

Marginals of each output qubit (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret (q[2]):
    Z basis: P(0) = 1/2 ≈ 0.500000    P(1) = 1/2 ≈ 0.500000
    X basis: P(+) = 1/2 ≈ 0.500000    P(−) = 1/2 ≈ 0.500000

Cross-checks:
  ρ_out through the Choi matrix, Tr_in[(ρ_inᵀ ⊗ I) J]: identical (exact)
```

#### A program without inputs

For `examples/bell.qif` the program has no inputs, so the spec is empty:
`lake exe qifc examples/bell.qif --emit sim --input ""`. The header reports
`program inputs  : (none)` and `work register   : dimension 4 → 1, …` (the two kets come from
the work register, §5.3), and $\rho_{\rm out}$ is the Bell state, with
$P(|00\rangle) = P(|11\rangle) = 1/2$:

```text
Output state ρ_out of the program wires (4 × 4, basis |ret.0 ret.1⟩; exact entries r + p√2 + i·(c + s√2) with r, p, c, s ∈ ℚ):
        |00⟩  |01⟩  |10⟩  |11⟩
  |00⟩  1/2   0     0     1/2
  |01⟩  0     0     0     0
  |10⟩  0     0     0     0
  |11⟩  1/2   0     0     1/2
```

### 5.11 Recipes

| Task | Command |
|---|---|
| Compile to OpenQASM 3 | `lake exe qifc prog.qif > prog.qasm` |
| Target an OpenQASM 2 toolchain | `lake exe qifc prog.qif --emit qasm2 > prog.qasm` |
| Inspect how a program elaborated | `lake exe qifc prog.qif --emit ir` |
| Measure the cost of higher-order cuts | compare `--emit stats` with and without `--no-simplify` |
| Check that a program is the channel you expect | `--emit sim` and compare the Choi matrix |
| Compute a probability for one input | `--emit sim --input "+0"` |
| Draw the circuit | `--emit viz` (narrow terminal: `--width 60`), or `--emit svg --out c.svg` and open it in a browser |
| Save any output to a file | `--out FILE` |
| Port a program from the LICS paper | add `#dialect lics` (or pass `--dialect lics`) |
| Write a first-order QC-QC program | `#dialect qcqc`; `qif` then returns `Q ⊗ P` |

---

## 6 Formal verification and proof guide

### 6.1 Architecture of `QifProof/`

| Directory / file | Role |
|---|---|
| `QifProof/Algebra/Sum.lean` | finite sums `lsum` over lists, with exchange and delta laws |
| `QifProof/Linear/` | matrices indexed by port lists (`Mat`, `Basis`, `Perm`, `Block`, `DSum`): products, Kronecker products, adjoints, block decompositions, partial traces, unitaries and isometries |
| `QifProof/Circuit/` | circuit semantics: unitarity (`Gate.lean`, `Semantics.lean`), multiplexers (`Mux.lean`), Lemma 1 (`Close.lean`), flat lowering (`Lower.lean`) |
| `QifProof/Sim.lean` | the sparse simulator computes the matrix semantics |
| `QifProof/Machine.lean` | determinism, progress, termination of the abstract machine, and agreement with `compile` |
| `QifProof/Dilate.lean` | typing of dilation and of the pipeline |
| `QifProof/Semantics/` | assignments (`Asn.lean`), the pure semantics `sem`/`denoteQ` (`Pure.lean`), simplification correctness (`Simplify.lean`), the CPM semantics (`CPM.lean`), dilation correctness (`Adequacy.lean`) |
| `QifProof/Compile/` | the compile specification (`Spec.lean`) and its proof per rule (`Route`, `Apply`, `Leaf`, `Mux`, `Cut`), soundness conditional on link legality and for first-order cuts (`Sound.lean`), adequacy (`Adequacy.lean`) |
| `QifProof/Causal/` | the causal logical relation and the fundamental lemma; the unconditional headline theorems (`Headline.lean`) |
| `QifProof/Test/` | kernel-checked tests |
| `QifProof/Audit.lean` | the axiom audit |

The dependency order is: scalars → linear algebra → circuit semantics → term semantics → compile
specification → causal relation → headline theorems → tests and audit.

### 6.2 Scalars: `Scalar`, `CliffordT` and ℚ(ζ₈)

The proofs are generic over a scalar type `K` with two type classes (`Qif/Algebra/Scalar.lean`):

- `Scalar K` extends `Lean.Grind.CommRing K` with a star (conjugation) operation, its laws, and
  rational constants `ofRat`;
- `CliffordT K` adds an element `ω` with `ω_pow4 : ω^4 = -1` and `star_ω : star ω = -ω³`, from
  which `iu = ω²`, `sqrt2 = ω - ω³` and `invSqrt2` are derived.

The concrete instance is `QOmega` (`Qif/Algebra/QOmega.lean`): a structure of four rationals
`a b c d`, with `instCommRing`, `instScalar`, `instCliffordT`, conjugation
`⟨a, b, c, d⟩ ↦ ⟨a, -d, -c, -b⟩`, and the norm lemmas `normSq_nonneg` and
`normSq_eq_zero_iff`. Because `K` is a `Lean.Grind.CommRing`, ring identities are discharged by
`grind`. Equalities of concrete small matrices and of compiled examples are decided by
evaluation in the kernel (`decide +kernel`), never by `native_decide`.

### 6.3 The linear-algebra layer

`Mat K xs ys := Basis ys → Basis xs → K` is a matrix from the port list `xs` to the port list
`ys` (rows indexed by `ys`). `Basis xs` is the set of basis states of the wires `xs`, with `split`,
`append` and the big-endian `flat`. Products `⬝`, Kronecker products `⊗ₖ`, adjoints `†`, blocks
`blk`, the partial trace `ptrace1` over the first wire, and the predicates `Unitary` and
`Isometry` are defined there, with closure lemmas such as `Mat.Unitary.mul`,
`Mat.Unitary.kron`, `Mat.Unitary.mux`, `Mat.Unitary.adj`, `Mat.Unitary.dsum`.

### 6.4 Circuit semantics and Lemma 1

- `Qif.Gate.unitary`, `Qif.Gate.mat_adj`: every gate is unitary and its adjoint gate denotes
  the conjugate transpose.
- `Qif.Circuit.denote_unitary` (T1): every circuit denotes a unitary.
- `Qif.Circuit.denote_adjoint`, `Qif.Circuit.denote_ctrl`.
- `Qif.Circuit.muxGate_apply`, `muxGate_ket`, `muxGate_plus`, `muxGate_denote_qubit`: the
  multiplexer is correct including phases.
- `Mat.NonSignal V`: for every $e$ on the closed wire there is $b$ with
  $V^\dagger (e \otimes I) V = I \otimes b$ (tex eq. 3).
- `Qif.Circuit.closeFirst_denote` (**Lemma 1**): under `NonSignal`, `closeFirst U` denotes
  `ptrace1 U ⊗ₖ id [w, w]`. The proof uses the commutant characterisation
  $h(E_{ij})\,U_{kl} = \delta_{jl}\,U_{ki}$ of `docs/qif-machine.tex` §5.
- `Qif.Circuit.closeFirst_ptrace1_unitary`, `closeFirst_swapThen`.

### 6.5 Term semantics

- **Assignments.** `Asn a = Basis (a.ports true) × Basis (a.ports false)`: a basis state of the
  positive and of the negative ports of a type; `CAsn Γ` one per variable.
- **Pure semantics.** `sem t : CAsn Γ → Asn a → K` is the ideal tensor of a Q-mode derivation
  (`docs/qif-machine.tex` p. 6), and `denoteQ t : Mat K (inputs Γ a) (outputs Γ a)` reads it as
  a matrix $\Gamma^+ a^- \to \Gamma^- a^+$.
- **CPM semantics.** `cpm t ρ ρ' β β'` is the doubled (ket, bra) tensor of a C-mode derivation:
  measurement, classical `if` and globals have their density-matrix meaning.
- **Simplification.** `Qif.Term.sem_substAt`, `sem_beta`, `sem_pairBeta`, `sem_pushMux` (one
  lemma per rule), then `Qif.sem_simplify` and `Qif.denoteQ_simplify` for the whole pass.
- **Dilation.** `Qif.cpm_dilateM` by induction and `Qif.cpm_eq_dilate` (T13):
  `cpm t ρ ρ' β β' = (dilate t).tensor ρ ρ' β β'`, the dilated pure tensor with environment
  inputs prepared in $|1\rangle$ (weight `cwt`) and sinks traced.

### 6.6 Compile soundness

The specification of a compiled value is eq. (1), entrywise (`QifProof/Compile/Spec.lean`):

```lean
def Compiled.Spec (v : Compiled Γ a) (T : CAsn Γ → Asn a → K) : Prop :=
  0 < v.r ∧ ∀ (ρ : CAsn Γ) (β : Asn a) (w : Fin v.s) (z : Fin v.r), z.val = 0 →
    (v.circ.denote : Mat K (inputs Γ a ++ [v.r]) (outputs Γ a ++ [v.s]))
      (append (outState Γ a ρ β) (w, ())) (append (inState Γ a ρ β) (z, ())) =
      if w.val = 0 then T ρ β else 0
```

Each combinator has a specification lemma (`gateV_spec`, `injV_spec`, `castV_spec`, `muxV_spec`,
`appV_spec`, `letPairV_spec`, `letSeqV_spec`, `closeAll_apply`, `cutOpen_apply`, `ofCut_spec`,
…), and `compileM_spec` assembles them. Cuts need the closure steps to be legal:

```lean
-- simplified from QifProof/Compile/Cut.lean and QifProof/Compile/Sound.lean
def ClosesLegal (K) : (ws : Ports) → Circuit (ws ++ xs) (ws ++ ys) → Prop
  | [], _ => True
  | w :: ws, U => Mat.NonSignal U.denote ∧ ClosesLegal K ws (closeFirst U)  -- up to reassociation

def linksLegal (K) : Term m Γ a → m = .q → Prop   -- every closure of every cut is legal
```

This gives the **conditional** theorems in `QifProof/Compile/Sound.lean`:
`compile_spec_of_legal` (T6), `compile_denote_of_legal`, `compile_apply_ket0`,
`compile_simplify_denote_of_legal`; and, for derivations all of whose cuts are first-order
(`firstOrderCuts`, no pending ports at all), the hypothesis is vacuous:
`linksLegal_of_firstOrder`, `compile_spec_firstOrder` (T7), `compile_apply_ket0_firstOrder`.
The next section removes the hypothesis altogether.

### 6.7 The causal logical relation

Non-signalling of a closed wire is not a property of one rule; it depends on the whole cut. Qif
proves it for every derivation with a logical relation over the **affine causal (Caus) model**,
formalised from first principles over exact scalars and finite index sets.

#### Generic algebra (`QifProof/Causal/Algebra.lean`)

- `FT`: a finite index type (an enumeration satisfying the Kronecker-delta law).
- `DT K A`: doubled tensors $A \times A \to K$ (ket index, bra index), with the symmetric pairing
  `pr`.
- `Obj K A`: a **tight** pair of a set of states `st` and of tests `te`, each the polar of the
  other ($X$ is a state iff $\langle X, E\rangle = 1$ for every test $E$, and vice versa), with
  canonical elements. `Obj.dual` swaps states and tests.
- Connectives:
  - `atomObj`: trace-one states; the only test is $\delta$;
  - `tensorObj O₁ O₂`: states are the bipolar of products of states;
  - `arrObj O₁ O₂ = (tensorObj O₁ O₂.dual).dual`: $\mathrm{St}(A \multimap B) = (\mathrm{St}\,A \boxtimes \mathrm{Te}\,B)^\circ$;
  - `seqObj O₁ O₂` via `SeqSet`: a doubled tensor $h$ is in $S \triangleleft T$ if contracting
    its second factor with any element of $T$ gives one and the same element of $S$. Tightness is
    the self-duality theorem `seq_te_iff`: $(\mathrm{St}\,A \triangleleft \mathrm{Te}\,B)^\circ = \mathrm{Te}\,A \triangleleft \mathrm{St}\,B$,
    proved elementarily in the affine model.
- `Obj.affine` (a functional constant on states takes the weighted value on weighted states) and
  `Obj.gen` (the generator lemma: a linear map sending a generating set into the states sends its
  bipolar there).

#### Types as objects (`Types.lean`)

`TObj a : Obj K (AF a)` interprets each type over its port assignments: atoms are first-order
(trace-one states, the single test $\delta$), and $\otimes$, $\triangleleft$, $\multimap$ are
`tensorObj`, `seqObj`, `arrObj` transported along the assignment bijections. `St a` and `Te a`
are its states and tests. `TObj_isFO`: first-order types are first-order objects.

#### Causal circuits (`Process.lean`)

A compiled circuit `c` of shape $\Gamma \vdash a$ is **causal**, `CausC K c`, if feeding it a state
of every context variable (`CStates`) and an arbitrary trace-one work state, and discarding the
work output, yields a state of $a$:

```lean
def CausC (K) (c : Circuit (inputs Γ a ++ [r]) (outputs Γ a ++ [s])) : Prop :=
  ∀ (σ : CStates K Γ) (σR : DT K (FT.fin r)), pr σR dlt = 1 → St a (outC c σ σR)
```

`causC_of_pack`: for a work register packed from two registers, product work states suffice.

#### Lemma 2 (`Leaf.lean`)

`leafSt_st`: a trace-one state on every positive leaf, tensored with $\delta$ on the negative
leaves, is a state of the type; `leafTe_te`: the reversed tensor is a test. `chanSt_st` and
`chanTe_te`: per-leaf trace-preserving kernels preserve states and tests.

#### Loops through trace-preserving kernels (`Loop.lean`)

- `TPK K d`: an affine trace-preserving kernel on one wire ($\sum_o k(o,o,i,i') = \delta_{ii'}$);
  `Chans K ws`: one per leaf; `PState K xs`: per-leaf trace-one states.
- `LoopTP ws M`: feeding per-leaf trace-one states into the open inputs, discarding the open
  outputs, and closing the pending block `ws` through arbitrary per-leaf trace-preserving kernels
  gives total weight 1.
- **Lemma A** `loop_nonSignal`: `LoopTP (w :: ws) M` implies that the first pending wire is
  non-signalling.
- **Lemma B** `loop_close_loopTP`: closing that wire with `closeFirst` preserves `LoopTP` for the
  remaining block.
- `closesLegal_of_loopTP`: hence every closure step is legal.

#### Rule lemmas and cuts

`LeafRules.lean`, `Cast.lean`, `Iso.lean`, `Rules.lean` and `Par.lean` show that every rule
builds a causal circuit from causal premises: the leaves (`causC_varV`, `causC_unitV`,
`causC_gateV`, `causC_injV`, `causC_castV`), the routing rules (`causC_exchV`, `causC_lamV`,
`causC_awaitV`, `causC_exposeV`, `causC_assocLV`, `causC_assocRV`, `causC_interchV`, using the
isomorphism lemmas `St_await`, `St_expose`, `St_assocL`, `St_assocR`, `St_interch`, `St_cast`),
and the parallel rules and multiplexer (`causC_pairV`, `causC_seqV`, `causC_letUnitV`,
`causC_muxV`, `causC_letPairQ`, `causC_letSeqQ`).
`Cut.lean` handles cuts: for a causal producer $P : \Gamma_p \vdash A$ and a causal consumer
$Q : \Gamma_q \vdash A \multimap Z$,

- `loopTP_cut`: the open cut closed through arbitrary per-leaf kernels is trace preserving: the
  loop is $\langle P' \otimes E, Q\rangle$ with $P'$ the producer precomposed with the kernels
  (`chanSt_st`), $E$ a Lemma 2 test of $Z$, and $Q \in \mathrm{St}(A \multimap Z)$;
- `causC_ofCut`: if the closure is legal, the closed cut is causal again.

#### The fundamental lemma (`Fundamental.lean`)

```lean
-- signatures abbreviated (implicit arguments omitted)
theorem Qif.Caus.fundamental : (t : Term m Γ a) → (h : m = .q) →
    linksLegal K t h ∧ CausC K (compileM t h).circ

theorem Qif.linksLegal_all (t : Term .q Γ a) : linksLegal K t rfl
```

By simultaneous induction on the derivation: at a cut, both premises are causal (induction
hypothesis), so the loop is trace preserving (`loopTP_cut`), every closure step is legal
(`closesLegal_of_loopTP`), and the closed cut is causal again (`causC_ofCut`).

#### Headline theorems (`Headline.lean`)

With `linksLegal_all`, every hypothesis disappears:

| Theorem | Statement |
|---|---|
| `Qif.compile_spec t` | `(compile t).Spec (sem t)` for every pure derivation (T6) |
| `Qif.compile_denote` | entrywise: on zero work input, output work is zero and the amplitude is `denoteQ t y x` |
| `Qif.compile_apply_ket0'` | on vectors: `C (ψ ⊗ |0⟩) = (⟦t⟧ ψ) ⊗ |0⟩` |
| `Qif.compile_simplify_denote` | `compile (simplify budget t)` realises `denoteQ t` |
| `Qif.adequacy M` | `cpm M ρ ρ' β β' = tracedCircuit (compile (dilate M).body) w z ρ ρ' β β'` (T14) |
| `Qif.adequacy_simplify` | the same for the simplified pipeline |

### 6.8 The abstract machine

`QifProof/Machine.lean`:

- `Machine.step_deterministic`: `step` is a function, so the machine is deterministic;
- `Machine.progress`: `step c = none ↔ c.IsFinal` (a configuration is stuck iff it is
  `⟨ret v, []⟩`), with `progress'` giving the successor;
- `Machine.steps_eval`, `Machine.steps_link`: evaluation of a derivation and of a link take
  exactly their cost;
- `Machine.run_eq_compile`:
  `steps (cost t) (init t) = some (.ret (compile t) .top) ∧ step (.ret (compile t) .top) = none`;
- `Machine.run_init`: with fuel at least `cost t`, the fuelled runner returns `compile t`;
- `Machine.terminates`: every configuration reachable from `⟨eval D, []⟩` reaches
  `⟨ret (compile D), []⟩`.

### 6.9 Adequacy

`tracedCircuit v w z ρ ρ' β β'` (`QifProof/Compile/Adequacy.lean`) is the traced,
$|1\rangle$-prepared, clean-work reading of a compiled dilated circuit: it sums over the
environment assignments $\sigma$ with weight `cwt` (α in $|1\rangle$, sinks traced) the product
of an amplitude of the circuit and the conjugate of another. The adequacy theorems state

$$
\llbracket M \rrbracket_{\rm CPM}(\rho, \rho', \beta, \beta')
= \mathtt{tracedCircuit}\big(\mathtt{compile}\,(\mathtt{dilate}\,M)\big)(w{=}0, z{=}0, \rho, \rho', \beta, \beta')
$$

for every C-mode program `M` (`Qif.adequacy`), and with `simplify` inserted
(`Qif.adequacy_simplify`). Earlier, conditional or first-order forms remain available:
`adequacy_of_legal`, `adequacy_simplify_of_legal`, `adequacy_firstOrder`,
`adequacy_simplify_firstOrder`, and `firstOrderCuts_of_B` (a Boolean checker for first-order
cuts that the kernel can run). `Qif.Examples.SwitchAdequacy.switch_adequacy` instantiates the
first-order form for the SWITCH after checking `switchSimp_firstOrder` in the kernel.

### 6.10 Lowering correctness

`QifProof/Circuit/Lower.lean`: `lower_run` and `lower_layout` describe the lowering;
`lower_denote` gives it entrywise; `Qif.lower_denote_eq` in matrix form:

```lean
theorem lower_denote_eq {c : Circuit xs ys} {f : FlatCircuit} (h : lower c = .ok f) :
    (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
      ((c.denote : Mat K xs ys) ⬝ (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†)
```

`denote_eq_of_sameLowering` lets two structured circuits be compared through their lowerings;
`QifProof/Test/Lower.lean` checks the flat sizes of the SWITCH (`switchSimp_lower`: 8 qubits,
18 gates, 6 swaps, at most 2 controls; `switchRaw_lower`: 14 qubits, 108 gates, 66 swaps, at
most 1 control).

### 6.11 Kernel-checked tests

All tests are theorems proved by `decide +kernel`, so they are checked by the Lean kernel, not by
compiled code.

| File | What it checks |
|---|---|
| `QifProof/Test/Switch.lean` | hand-built SWITCH: `globals_Dx`, `raw_closures` (3), `simp_closures` (0), `env_shape` (6 α, 6 ζ), `simp_work`, `simp_clean`, `simp_choi` (Choi = Kraus reference), `simp_traceSum` (= 4), `simp_plus` (3/4), `simp_swapped` (1/2), `raw_eq_simp`, `raw_clean`, `raw_choi`, `raw_traceSum`, `raw_plus`, `raw_swapped` |
| `QifProof/Test/SwitchAdequacy.lean` | `switchSimp_firstOrder`, `switch_adequacy`, `switchSimp_compiled` |
| `QifProof/Test/Regression.lean` | the 16 regression cases, through both pipelines, and two rejections |
| `QifProof/Test/Frontend.lean` | the surface SWITCH (`switch_type`, `switch_closures`, `switch_simp_choi`, `switch_simp_plus`, the unsimplified variants), dialects (`dialect_new_arms`, `dialect_lics_arms`, `dialect_lics_new_mirror`, `dialect_lics_new_differ`, `dialect_default_new`, `dialect_directive_lics`, `dialect_override`), other examples (`choose_gate_choi`, `qcqc_choose_choi`, `dephase_type`, `bell_type`), `branch_order_irrelevant`, and every rejection (`reject_*`); it also checks that the files in `examples/` are equal to the literals tested |
| `QifProof/Test/Lower.lean` | flat sizes of the SWITCH |
| `QifProof/Test/MachineExample.lean` | the machine trace of `(λf. f x) G`: `betaT_closures`, `betaT_work`, `betaT_full`, `closeFirst_stages`, `stages_total` |

### 6.12 The axiom audit

`QifProof/Audit.lean` imports the proofs and, for every headline theorem and test, runs
`#print axioms` under `#guard_msgs`:

```lean
/-- info: 'Qif.QOmega.instCommRing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.QOmega.instCommRing
```

`#guard_msgs` compares the message with the doc comment, so `lake build` **fails** if any audited
declaration starts to depend on `sorryAx` (a `sorry`), on a custom `axiom`, or on
`Lean.ofReduceBool` (which `native_decide` introduces). The only axioms allowed are Lean's three
standard ones: `propext`, `Classical.choice` and `Quot.sound`.

### 6.13 Reproducibility checklist

1. Install elan; the `lean-toolchain` file selects Lean 4.36.0.
2. Rebuild everything from scratch:

   ```sh
   lake clean && lake build
   ```

   This re-checks every proof, every `decide +kernel` test and every `#guard_msgs` in the audit.
3. Run the smoke test and compare with [§2.3](#23-smoke-test):

   ```sh
   lake exe smoke
   ```

4. Check that no proof shortcut is present:

   ```sh
   grep -rn "sorry" Qif QifProof
   grep -rn "native_decide" Qif QifProof
   grep -rn "^axiom" Qif QifProof
   ```

   The only hits should be in comments and documentation (the audit's own explanation).
5. Optionally, run the independent NumPy check `python3 python/qcqc_bridge.py`
   ([§2.5](#25-the-independent-python-cross-check)).
6. Compile the examples and compare with this manual: `lake exe qifc examples/switch.qif --emit
   stats`, `--emit sim`, and the rejections in `examples/bad/`.

### 6.14 Theorem index

| Theorem | File | Section |
|---|---|---|
| `Qif.QOmega.instCommRing`, `normSq_nonneg`, `normSq_eq_zero_iff` | `Qif/Algebra/QOmega.lean` | 6.2 |
| `Qif.Circuit.denote_unitary` | `QifProof/Circuit/Semantics.lean` | 6.4 |
| `Qif.Circuit.closeFirst_denote` | `QifProof/Circuit/Close.lean` | 6.4 |
| `Qif.Sim.run_spec`, `Qif.Sim.apply_eq_denote` | `QifProof/Sim.lean` | 5.9 |
| `Qif.dilate_typed`, `Qif.dilate_quantum` | `QifProof/Dilate.lean` | 4.3 |
| `Qif.denoteQ_simplify`, `Qif.sem_simplify` | `QifProof/Semantics/Simplify.lean` | 6.5 |
| `Qif.cpm_eq_dilate` | `QifProof/Semantics/Adequacy.lean` | 6.5 |
| `Qif.compile_spec_of_legal`, `Qif.compile_spec_firstOrder` | `QifProof/Compile/Sound.lean` | 6.6 |
| `Qif.loop_nonSignal`, `Qif.loop_close_loopTP`, `Qif.closesLegal_of_loopTP` | `QifProof/Causal/Loop.lean` | 6.7 |
| `Qif.Caus.leafSt_st`, `Qif.Caus.leafTe_te` | `QifProof/Causal/Leaf.lean` | 6.7 |
| `Qif.Caus.loopTP_cut`, `Qif.Caus.causC_ofCut` | `QifProof/Causal/Cut.lean` | 6.7 |
| `Qif.Caus.fundamental`, `Qif.linksLegal_all` | `QifProof/Causal/Fundamental.lean` | 6.7 |
| `Qif.compile_spec`, `Qif.compile_denote`, `Qif.compile_apply_ket0'`, `Qif.compile_simplify_denote`, `Qif.adequacy`, `Qif.adequacy_simplify` | `QifProof/Causal/Headline.lean` | 6.7, 6.9 |
| `Qif.Machine.step_deterministic`, `progress`, `run_eq_compile`, `run_init`, `terminates` | `QifProof/Machine.lean` | 6.8 |
| `Qif.lower_denote_eq` | `QifProof/Circuit/Lower.lean` | 6.10 |
| `Qif.Examples.SwitchTest.simp_plus`, `simp_swapped`, `raw_plus`, `raw_swapped` | `QifProof/Test/Switch.lean` | 1.5, 6.11 |
| `Qif.Examples.SwitchAdequacy.switch_adequacy` | `QifProof/Test/SwitchAdequacy.lean` | 6.9 |

---

## 7 Appendix: glossary and file index

### 7.1 Glossary

| Term | Meaning |
|---|---|
| **α (environment input)** | a qubit wire added by dilation, prepared in $\|1\rangle$ |
| **ζ (environment sink)** | a free variable of type `Q ⊸ I` added by dilation; physically an output wire that is traced out |
| **Bool-free** | a type with no `Bool`; only such C-mode values may enter `embed` |
| **C-mode / Q-mode** | the classical-control and the pure checking modes |
| **Closure** | one application of the macro `closeFirst` to a pending negative wire of a cut |
| **Cut** | an application, `let (a ⊗ b)`, or `let h ◁ q`: a rule that connects a producer to a consumer |
| **Dialect** | the convention fixing which branch of `qif` is `then` (`new`, `lics`, `qcqc`) |
| **Dilation** | the translation of measurements, Booleans, classical `if` and globals into pure λ_qif with environment wires |
| **First-order (FO)** | a type with no `⊸` |
| **Flat circuit** | a list of multi-controlled qubit gates on numbered qubits |
| **Lemma 1** | correctness of the closure macro for non-signalling unitaries |
| **Lemma 2** | per-leaf states and tests are states and tests of the type |
| **Link legality** | every closure step of every cut is non-signalling (`linksLegal`) |
| **mux** | the internal quantum conditional, `mux(c, arm₀, arm₁)`, control last in circuits |
| **Non-signalling** | $U^\dagger(a \otimes I)U = I \otimes b_a$ for the closed wire |
| **Pending wire** | a negative port of a cut formula that must be fed back |
| **Port** | a wire of a type, positive (out of the value) or negative (into it) |
| **Record** | one `gate` or `bswap` of the structured IR |
| **Work register** | the packed ancilla wire; enters in $\|0\rangle$ and leaves in $\|0\rangle$ |

### 7.2 File index of the compiler

| File | Contents |
|---|---|
| `Qif/Frontend/AST.lean` | surface AST, dialects, error kinds and rendering |
| `Qif/Frontend/Lexer.lean` | UTF-8 decoding and tokens |
| `Qif/Frontend/Parser.lean` | the grammar of §3.3 |
| `Qif/Frontend/Elab.lean` | inference and construction of intrinsic derivations |
| `Qif/Frontend/Print.lean` | pretty-printing of types and terms (`--emit ir`) |
| `Qif/Syntax.lean` | `Ty`, `Ctx`, `Split`, `Exchange`, `Term` |
| `Qif/Circuit/Ports.lean` | `Ty.ports`, `ctxPorts`, `inputs`, `outputs` |
| `Qif/Circuit/Gate.lean`, `Basic.lean`, `Route.lean`, `Close.lean` | gates, circuit IR, routing, the closure macro |
| `Qif/Circuit/Lower.lean` | flat lowering |
| `Qif/Dilate.lean` | Pass 2 |
| `Qif/Simplify.lean` | Pass 3 |
| `Qif/Compile.lean` | Pass 4 |
| `Qif/Compiler.lean` | passes, pipeline, artifacts, programs |
| `Qif/Machine.lean` | the abstract machine |
| `Qif/Sim.lean`, `Qif/Channel.lean` | exact simulator, channel extraction |
| `Qif/Qasm.lean` | OpenQASM printers, the flat listing, and wire roles |
| `Qif/Viz.lean` | circuit diagrams: `Viz.text` (`--emit viz`) and `Viz.svg` (`--emit svg`) |
| `Qif/Simulate.lean` | `--emit sim --input`: input parsing, exact $\rho_{\rm out}$ over ℚ(ζ₈), $P(z)$, marginals, Choi cross-check |
| `Qif/ParamNames.lean` | source names of `main`'s parameters, for labels |
| `Qif/Examples/Switch.lean`, `Qif/Examples/Regression.lean` | test programs as Lean terms |
| `Cli.lean` | `qifc` |
| `Main.lean` | `smoke` |
