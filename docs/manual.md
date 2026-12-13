# The Qif Manual

*A verified, dagger-free compiler for higher-order quantum control, measurement and unbounded
`while`, in Lean 4.*

Japanese version: [Japanese manual (manual.ja.md)](manual.ja.md) ·
Repository overview: [README](../README.md) ·
Design background: [design note](qcqc-qif-design.md), [architecture plan](architecture-plan.md) ·
Research notes: [finite cut elimination with side outputs](seq-progress.tex),
[measured `while` under higher-order control](while-progress.tex)

---

## Contents

1. [Theory and motivation](#1-theory-and-motivation)
   1. [What Qif is](#11-what-qif-is)
   2. [Higher-order coherent control: λ_qif](#12-higher-order-coherent-control-λ_qif)
   3. [Measurement and classical control: the QC-QC arXiv paper](#13-measurement-and-classical-control-the-qc-qc-arxiv-paper)
   4. [Types, modes, signed ports and widths](#14-types-modes-signed-ports-and-widths)
   5. [The finite quantum SWITCH: 3/4 versus 1/2](#15-the-finite-quantum-switch-34-versus-12)
   6. [Why dagger-free: side outputs instead of uncomputation](#16-why-dagger-free-side-outputs-instead-of-uncomputation)
   7. [Unbounded `while` under coherent control: 2/3 versus 1/2](#17-unbounded-while-under-coherent-control-23-versus-12)
   8. [What is proved, in one page](#18-what-is-proved-in-one-page)
2. [Installation and quickstart](#2-installation-and-quickstart)
3. [Surface language reference](#3-surface-language-reference)
4. [The dagger-free finite machine](#4-the-dagger-free-finite-machine)
5. [Unbounded `while` and the SWAP-clock operational semantics](#5-unbounded-while-and-the-swap-clock-operational-semantics)
6. [OpenQASM 3.0 synthesis, visualizer and exact simulator](#6-openqasm-30-synthesis-visualizer-and-exact-simulator)
7. [Formal proof guide](#7-formal-proof-guide)
8. [Appendix: glossary and file index](#8-appendix-glossary-and-file-index)

**How to read this manual.** Chapters 1 and 2 are for everybody. Chapter 3 is the reference for
writing `.qif` programs. Chapters 4 and 5 explain how the compiler works inside: chapter 4 for
finite programs, chapter 5 for programs with `while`. Chapter 6 is the reference for the
command-line tool and for every output format. Chapter 7 is a guide to the Lean proofs.

**Conventions.** Shell commands are run from the repository root. `lake exe qifc ARGS` runs the
compiler; in prose it is called `qifc`. Listings marked *representative* show the structure of an
output; the counts they contain (qubits, gates, swaps, probabilities) are the exact values
computed by the compiler and verified in the Lean kernel (`QifProof/Test/` and
`QifProof/While/CheckWhileClock.lean`). Command listings in this manual are quoted verbatim from
running `lake exe smoke` and `lake exe qifc` in this repository.

---

## 1 Theory and motivation

### 1.1 What Qif is

Qif is a compiler from a small, typed, linear quantum programming language to qubit circuits.
The language combines three lines of work:

- **Higher-order coherent control** from the λ_qif calculus of Hirata and Tsukada,
  [arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1) (LICS 2026). A quantum conditional
  `qif` may return *functions*, so a program can build a superposition of two different
  *processes* (for example, two orders of composing channels) and apply it later.
- **Measurement and classical control** from the QC-QC arXiv paper *A Physically-Realisable
  Quantum Programming Language with Quantum-Controlled Quantum Channels*: `meas`, the type
  `Bool`, the classical `if`, and reusable global definitions, together with the *syntactic
  dilation* that turns a program with measurements into a pure program plus environment wires.
- **Unbounded measured iteration**: a C-mode `while` loop whose body may measure, may contain
  nested loops and higher-order code, and whose resulting channel may be used *coherently*
  inside a `qif`.

The compiler is written in Lean 4 and runs as an ordinary executable (`qifc`). Every pass is a
total Lean function, and the theorems in `QifProof/` are about those very functions. Scalars are
exact elements of the cyclotomic field ℚ(ζ₈), so even simulation results are exact.

Two design decisions run through the whole system.

1. **No adjoints.** The compiled circuit contains only forward gates of the source program. No
   inverse circuit is ever synthesised, no closure ancilla is allocated, and there is no work
   register to return to `|0⟩`. Pending wires of higher-order cuts are carried as explicit
   *side outputs* of machine values (§1.6 and chapter 4).
2. **No measurement of where a branch is.** A `while` program is executed round by round. The
   only thing ever measured by the controller is a single bit `p₀` that says whether the whole
   program has returned. Where each coherent branch is waiting is kept in a coherent one-hot
   register and moved only by SWAP gates (§1.7 and chapter 5).

The canonical finite example, used throughout this manual, is the **quantum SWITCH** of two
dephasing channels (`examples/switch.qif`):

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
and inside `embed { … }` (pure, Q-mode code) uses `qif` to build the function `λy. g (f y)` if
the control is `|1⟩` and `λy. f (g y)` if it is `|0⟩`. The result is a *pending* pair `h ◁ q` of
a function and the control. Applying `h` to `x` and then `await`-ing releases the pair
`target ⊗ control`.

The canonical `while` example (`examples/while_switch.qif`) replaces `Dz` and `Dx` by a loop
that runs a random number of rounds, and `Z`:

```text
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
```

### 1.2 Higher-order coherent control: λ_qif

λ_qif is a linear λ-calculus whose types are built from finite qubit systems:

$$
P ::= \mathsf{qreg}\;k \mid I \mid P \otimes P \mid P \triangleleft P \mid P \multimap P
\qquad (Q := \mathsf{qreg}\;1).
$$

- `qreg k` is a register of `k` qubits (`Q = qreg 1` is the qubit), and $I$ is the trivial
  system.
- $A \otimes B$ is the tensor product.
- $A \triangleleft B$ (read "A before B", the *sequential* connective of BV logic) is a pair
  whose left component may still be waiting for input that depends on the right component's
  causal past. Its only eliminators are the ones that respect this order.
- $A \multimap B$ is a linear function: it consumes its argument exactly once.

The quantum conditional has one typing rule:

$$
\frac{\Delta_0\vdash_Q c:Q\qquad \Delta_1\vdash_Q t:P\qquad \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft Q}
$$

The two branches share the *same* linear context $\Delta_1$: whatever resources one branch
uses, the other uses too. The result has type $P \triangleleft Q$: the branch value comes first,
and the control is still attached behind it. Even when $P$ is a function type, the result is a
coherent superposition of the two functions, indexed by the control.

The remaining Q-mode constructs are structural:

| Construct | Type | Meaning |
|---|---|---|
| `await` | $A \triangleleft B \to A \otimes B$, $A$ first-order | release a sequential pair once its left component is a plain value |
| `expose` | $(X \multimap (A \triangleleft F)) \to (X \multimap A) \triangleleft F$, $F$ first-order | move a first-order tail out of a function |
| `assocL` | $(A \triangleleft B) \triangleleft C \to A \triangleleft (B \triangleleft C)$ | reassociate to the right-nested form |
| `assocR` | $A \triangleleft (B \triangleleft C) \to (A \triangleleft B) \triangleleft C$ | reassociate to the left-nested form |
| `interch` | $(A \triangleleft C) \otimes (B \triangleleft D) \to (A \otimes B) \triangleleft (C \otimes D)$ | the BV interchange (medial) law |
| `let h ◁ q = M in (N₁ ◁ N₂)` | from $M : A \triangleleft B$ | `h` may be used only in `N₁`, `q` only in `N₂` |
| gates, `inj n N`, casts | | unitary gates; zero extension `qreg n ⊸ qreg N`; isomorphisms such as $I \otimes A \cong A$ |

`await` requires its left component to be **first-order** (no $\multimap$): a function that is
still waiting for its argument cannot be released. This is exactly why the SWITCH applies `h x`
*before* `|> await`. In the dagger-free machine both associations and `expose` may occur
anywhere, with no restriction on the context or on whether `A` is higher-order (§4.8).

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
\Delta^\sharp,\;\vec\alpha:Q,\;\vec\zeta:(Q\multimap I) \vdash_Q M^\sharp:A^\sharp ,
$$

where $\sharp$ replaces `Bool` by a qubit, each $\alpha$ is an *environment input* prepared in
$|1\rangle$, and each $\zeta$ is an *environment sink*: a function into $I$ that swallows a qubit.
A measurement becomes a CNOT into a fresh $\alpha$ followed by sending the copy into a fresh
$\zeta$; tracing out the sinks at the end recovers the measured channel. Writing $V$ for the
unitary of the compiled forward circuit and $z$ for its preparation qubits (§1.4), the semantics
is preserved in the sense

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   \big[V\big(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha
   \otimes |0\cdots0\rangle\langle0\cdots0|_z\big)V^\dagger\big]\right),
$$

with $s$, $r$ the encoding and read-out of `Bool`s. In Qif this is the dilation theorem
`Qif.cpm_eq_dilate` combined with the machine adequacy `Qif.pipeline_adequate` (§7.4, §7.5).

### 1.4 Types, modes, signed ports and widths

Qif checks every term in one of two **modes**:

| Mode | Judgement | Available | Not available |
|---|---|---|---|
| **Q** (quantum, pure) | `Δ ⊢_Q M : P` | λ_qif: λ, application, `⊗`, `◁`, `let h ◁ q`, `qif`, `await`, `expose`, `assocL`, `assocR`, `interch`, gates, kets, `inj` | `Bool`, `meas`, `true`/`false`, classical `if`, `while`, instantiating globals |
| **C** (classical control) | `Γ ; Δ ⊢_C M : A` | λ, application, `⊗`, `let`, `meas`, `Bool`, `if`, `while`, globals, gates, kets, `inj`, `embed { … }` | `◁`-pairs, `let h ◁ q`, `qif`, the postfix operators |

`embed { M }` checks `M` in Q-mode and returns its value to C-mode. A C-mode variable can be used
inside `embed` only if its type is **Bool-free**; a measuring channel `f : Q ⊸ Q` is Bool-free
and can therefore be used coherently inside `qif`, even though its implementation measures, and
even though it may be a `while` loop.

The surface types are

$$
A ::= Q \mid \mathsf{Bool} \mid I \mid \mathsf{qreg}\;k \mid A \otimes A \mid A \triangleleft A \mid A \multimap A .
$$

A type is **first-order** (FO) when it contains no $\multimap$. Internally, the Lean type `Ty` has
constructors `one` ($I$), `bit` (`Bool`), `qreg k`, `tensor`, `seq` ($\triangleleft$) and `arr`
($\multimap$); `Q = qreg 1` and `sink = Q ⊸ I`.

**Signed ports.** The circuit interpretation assigns to each type a list of *positive* ports
$A^+$ (wires flowing out of a value) and *negative* ports $A^-$ (wires flowing into it):

| $T$ | $T^+$ | $T^-$ |
|---|---|---|
| `qreg k` | $k$ qubits | none |
| `Bool` | one qubit | none |
| $I$ | none | none |
| $A \otimes B$, $A \triangleleft B$ | $A^+ B^+$ | $A^- B^-$ |
| $A \multimap B$ | $A^- B^+$ | $A^+ B^-$ |

so that $(A \multimap B)^\pm = A^\mp B^\pm$. A derivation of $\Gamma \vdash A$ compiles to a
circuit with inputs $\Gamma^+ A^-$ and outputs $\Gamma^- A^+$, plus the preparation qubits on
the input side. A function value therefore has its argument as an *input* wire and its result as
an *output* wire, and a sink $\zeta : Q \multimap I$ has no positive port and one negative port:
in the context it is a physical **output** wire. This is why environment sinks need no "discard"
gate in the middle of a pure circuit.

**Widths.** The width of a type is the number of positive minus negative qubits,

$$
w(A) = a^+ - a^-, \qquad w(A \multimap B) = w(B) - w(A).
$$

| Type | $a^+$ | $a^-$ | $w$ |
|---|---|---|---|
| `Q` | 1 | 0 | 1 |
| `Q ⊸ Q` | 1 | 1 | 0 |
| `Q ⊸ I` (a sink) | 0 | 1 | −1 |
| `Q ⊸ (Q ⊸ Q)` | 1 | 2 | −1 |
| `(Q ⊸ Q) ⊸ Q` | 2 | 1 | 1 |
| `(Q ⊸ Q) ◁ Q` | 2 | 1 | 1 |

A width can be negative. A machine that insists on storing a value of type $A$ on exactly
$w(A)$ wires gets stuck on such values; the side-output machine of chapter 4 gives every value an
extra list of wires it owes to its context and so never needs a nonnegative width.

**The boundary of a compiled term.** For $\Gamma \vdash_Q t : A$ the compiled forward list has
the interface

$$
\Gamma^+\, A^-\, W_p \longrightarrow A^+\, \Gamma^-,
\qquad p = w(A) - w(\Gamma) \ge 0,
$$

where $W_p$ are $p$ preparation qubits, initialised to $|0\rangle$ and consumed by the circuit.
They come from the register injections (`inj`, and the constant kets of Q-mode). There is no
work register.

### 1.5 The finite quantum SWITCH: 3/4 versus 1/2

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

You can see the sharing in the generated circuit (§6.3): in both arms, the dephaser `g = Dx`
writes to the environment qubits `q[0]`–`q[2]` and `f = Dz` to `q[3]`–`q[5]`, regardless of which
one runs first.

### 1.6 Why dagger-free: side outputs instead of uncomputation

Consider a term of type $(X \multimap A) \triangleleft F$: a function that, *when its argument
arrives*, will also produce the first-order wires $F$. `expose` creates such terms, and `assocR`
and `letSeq` produce them in the middle of larger computations. A compilation strategy that asks
for a separate, self-contained store of wires for the value of type $X \multimap A$ can get stuck
here, even when the whole term is closed: the wires for $F$ simply do not exist until the
function is applied, and the number of wires such a store would need, $w(X \multimap A)$, can be
negative.

One way out is to close the pending negative ports immediately by running a piece of circuit,
undoing it, and running it again. That requires the inverse of every gate involved, a fresh
ancilla for every closure, and a work register that must provably return to $|0\rangle$.

Qif v2 takes the other way, following `docs/seq-progress.tex`:

- **A value may owe wires to its context.** A machine value of type $A$ is written
  $V_A(n, e)$: it has $n$ input wires and $e$ ordered *side outputs*, with
  $n - e = w(A)$. A negative-width function is simply a value with more side outputs than
  inputs. Side outputs are physical wires; they are invisible to the source client of $A$, and
  their positions are recorded in the machine type.
- **Plans are first-class.** A computation plan $T_A(n, e)$ is a finite tree of five
  constructors (`ret`, `pre`, `post`, `keep`, `case`). The control of a `qif` is the last input
  of a `case` node and leaves as its last side output: it travels as an ordinary wire.
- **Every sequence plan splits.** A plan for $A \triangleleft B$ always decomposes into a plan
  for $A$ followed by a plan for $B$, even under nested `case` nodes (the splitting lemma, §4.7).
  This is what removes the need to inspect the future clients of an association.

The consequences are concrete and machine-checked:

| Property | Statement | Lean |
|---|---|---|
| Forward gates only | Every gate of the compiled list is a gate symbol of the source | `Qif.compileQ_gates`, `Qif.pipeline_gates` |
| Arbitrary gate interpretation | Correctness holds for any interpretation of the gate names, so the compiler never needs to know or build an inverse | `Qif.compileQ_sem` over `[GateInterp K]` |
| No work register | Preparation qubits start in $\lvert0\rangle$ and are consumed; nothing has to be returned clean | `Qif.compileQ_denote` |
| Unrestricted structure | Both associations and `expose` may occur anywhere; neither context nor result needs to be first-order | `Qif.compileQ_total` |

### 1.7 Unbounded `while` under coherent control: 2/3 versus 1/2

The C-mode loop `while x => S` runs a body `S : Bool ⊗ X` on a first-order state `X`; `false`
exits with the state and `true` runs the body again. Its meaning is the least fixpoint

$$
\llbracket \mathsf{while}(x.S) \rrbracket = \mu L.\,(B + L\circ D) = \sum_{r\ge0} B\circ D^{r},
$$

where $B$ and $D$ are the exit and continue blocks of the body. A loop can run for an unbounded
number of rounds, and it may never return.

Now put such a loop under coherent control. In §1.1, `F` tosses a fair coin per round, applies
`X` on heads and continues, and exits on tails. The SWITCH builds a superposition of the two
orders `F` then `Z` (control $|0\rangle$) and `Z` then `F` (control $|1\rangle$), with one
logical instance of `F` shared by both orders. A run that exits after $r$ body entries has
applied $X^{r-1}$, and since $X^{r-1}Z = (-1)^{r-1} Z X^{r-1}$ the two orders differ by the sign
$(-1)^{r-1}$. With control $|+\rangle$ and target $|0\rangle$, the round-$r$ contribution has
weight $2^{-r}$ and puts the control into $|+\rangle$ exactly when $r$ is odd:

$$
P(+) = \sum_{j\ge0} 2^{-(2j+1)} = \tfrac12 + \tfrac18 + \tfrac1{32} + \cdots = \tfrac23 .
$$

The two orders finish their loop at *different times inside the circuit*: in one order the loop
is the first thing to run, in the other it comes after `Z`. A classical scheduler that keeps
track of *where* each branch is waiting (by recording it, or by measuring it) learns the order and
destroys the interference. Measuring the waiting site once, after round 0, already drops the
probability to $\tfrac12$ (`255/512` through round 8).

Qif executes the loop on a **coherent SWAP clock** (chapter 5):

- one bit $p_0$ marks the *running* position and one bit $p_j$ per physical call site marks
  *waiting at site j*; the register is one-hot, and superpositions of positions are allowed;
- ordinary gates fire under $p_0 = 1 \wedge g$; a wait is $\mathrm{SWAP}(p_0, p_j)$ under the
  branch guard $g$ alone; omitting the condition $p_0 = 1$ lets the same SWAP park a running
  amplitude *and* release the one parked there in the previous round;
- at the end of each round only $p_0$ is measured: outcome 1 returns, outcome 0 keeps the whole
  pending state, adds one layer of loop bodies at the frontier, and starts the next round.

Two kinds of names make the interference come out right. A **logical call** `a` owns the
environment register of one source call (the coin of `f`), and is shared by both orders; a
**call site** `j` owns the wait bit `p_j`, and the two textual occurrences of `f` (before and
after `Z`) are different sites. The kernel-checked values (through round 8):

| Quantity | Value | Lean |
|---|---|---|
| Halted mass | 255/256 | `switch_totals_8` |
| Pending mass | 1/256 | `switch_totals_8` |
| Halted and `+` | 85/128 → 2/3 | `switch_totals_8`, `switch_plus_1/3/5/7` |
| Halted and `+`, wait site measured after round 0 | 255/512 → 1/2 | `switch_measured_wait_8` |

The two finite numbers of §1.5 and the two limits here tell the same story: *the location of a
coherent branch, like the identity of its environment record, must never be classical
information*.

### 1.8 What is proved, in one page

**Finite programs** (`QifProof/Machine/`, `QifProof/Semantics/`, `QifProof/Circuit/`). For every
well-typed derivation, with no hypothesis on the shape of its cuts:

- the machine compiler terminates once the step budget is large enough (`Qif.compileQ_total`),
  and its result does not depend on the budget (`Qif.compileQ_unique`);
- with its preparation qubits in $|0\rangle$, the compiled forward list denotes the pure
  semantics $\llbracket t\rrbracket_Q$, for any interpretation of the gate symbols
  (`Qif.compileQ_sem`, `Qif.compileQ_denote`);
- the CPM semantics of every C-mode program equals the traced, $|1\rangle$-prepared reading of
  the compiled dilation, with or without simplification, before and after flat lowering
  (`Qif.pipeline_adequate`, `Qif.pipeline_lower_adequate`);
- every gate of the output is a gate symbol of the source (`Qif.compileQ_gates`,
  `Qif.pipeline_gates`);
- the stack machine is deterministic, a state is stuck exactly when it is final, and the
  executor reaches every big-step run (`Qif.State.step_deterministic`,
  `Qif.State.step_eq_none_iff`, `Qif.exec_of_runs`).

**`while`** (`QifProof/While/`):

- the graded loop series is the unique solution of $W(u) = uB(u) + uW(u)D(u)$
  (`whileLoop_fixpoint`, `whileLoop_unique`), and its partial sums telescope against the pending
  mass (`telescoping_eq`, `telescoping_le`);
- the clock instructions preserve one-hotness and never touch a parked amplitude
  (`ctrlGate_preserves_oneHot`, `waitGate_preserves_oneHot`, `sector_ctrlGate_wait`,
  `sector_waitGate_other`);
- the wait recurrence and the transfer identity hold (`ClockInstr.swapClock_recurrence`,
  `roundReturned_eq_transferPoly`);
- lazy unfolding is exact on the actual pending states (`earliest_arrival`,
  `unfolding_preservation`);
- the `p₀` measurement is a complete instrument and every reachable non-final configuration has
  a prescribed next step, even in rounds where nothing halts (`measurement_completeness`,
  `while_operational_progress`, `zero_halting_still_progresses`);
- the marked dilation lemma holds (`marked_dilation_channel`), and for first-order
  constant-step loop chains the cumulative return is exactly the graded sum
  $\mathrm{Return}_{\le n} = \sum_{k\le n} C_{M,k}$ (`returnLe_eq_gradedSum`), increasing in the
  Loewner order to the least fixpoint (`returnLe_monotone_loewner`, `returnInf_leastFixpoint`);
- the four benchmarks are executed exactly in ℚ(ζ₈) in the kernel through round 8.

The whole-language `while` adequacy $\mathrm{Return}_{\le n}(M) = \sum_{k\le n} C_{M,k}$ and
$\mathrm{Return}_\infty(M) = \llbracket M\rrbracket_{\rm CPM}$ is the paper proof of
`docs/while-progress.tex`; the Lean development covers its clock, unfolding, progress and
dilation components in general and its graded adequacy for loop chains (§7.8).

The proofs use no `sorry`, no custom axiom and no `native_decide`; the axiom audit in
`QifProof/Audit.lean` checks this at every build.

---

## 2 Installation and quickstart

### 2.1 Requirements

| Component | Version | Notes |
|---|---|---|
| [elan](https://github.com/leanprover/elan) | any recent | installs the toolchain pinned in `lean-toolchain` |
| Lean 4 / Lake | **4.36.0** (`leanprover/lean4:v4.36.0`) | no external Lean packages (no Mathlib) |
| Python 3.10+ | optional | `python/check_while_clock.py` (standard library only) |
| NumPy | optional | only for the floating-point cross-check `python/qcqc_bridge.py` |
| A browser | optional | to view `--emit svg` output |

> On macOS 27, `lake exe smoke` failed with a dyld error under Lean 4.19.0; the toolchain was
> raised to 4.36.0 to fix it.

### 2.2 Building

```sh
git clone <repository> qif-lean
cd qif-lean
lake build
```

`lake build` builds the default targets declared in `lakefile.toml`: the library `Qif` (the
compiler, including the `while` back end in `Qif/While/`), the library `QifProof` (the proofs,
kernel-evaluated tests and the axiom audit), and the executables `qifc` (root `Cli.lean`),
and `smoke` (root `Main.lean`). Building `QifProof` re-checks
every proof, every kernel-evaluated test (`decide +kernel`) and every axiom-audit guard; a
regression in any of them makes the build fail.

A clean rebuild, which is what the reproducibility checklist of §7.10 asks for:

```sh
lake clean && lake build
```

### 2.3 The smoke test

```sh
lake exe smoke
```

The smoke test compiles the hand-built SWITCH through both pipelines, checks its Choi matrix and
both probabilities exactly, runs the 16-case regression suite, checks that a deliberately
wrong variant is rejected, and verifies the `while` SWITCH through round 8 (comparing the coherent
SWAP clock against a run with measured wait sites):

```text
SWITCH dilate → compile: neg. cuts = 3, nodes = 6937, records = 637, prep = 0, env = 6 α / 6 ζ
  Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
SWITCH dilate → simplify → compile: neg. cuts = 0, nodes = 10231, records = 751, prep = 0, env = 6 α / 6 ζ
  Choi = SWITCH: true, P(+) = 3/4, swapped sinks P(+) = 1/2
  higher-order beta: compile = true, simplify+compile = true, neg. cuts … -> …
  injection 1 to 2: compile = true, simplify+compile = true, neg. cuts … -> …
  cast and unit: compile = true, simplify+compile = true, neg. cuts … -> …
  cast between registers: compile = true, simplify+compile = true, neg. cuts … -> …
  function-valued SWITCH: compile = true, simplify+compile = true, neg. cuts … -> …
  open SWITCH / 16 inputs: compile = true, simplify+compile = true, neg. cuts … -> …
  SWITCH / two pending ports: compile = true, simplify+compile = true, neg. cuts … -> …
  relative phase: compile = true, simplify+compile = true, neg. cuts … -> …
  unequal branch work: compile = true, simplify+compile = true, neg. cuts … -> …
  higher-order padded arms: compile = true, simplify+compile = true, neg. cuts … -> …
  expose with memory: compile = true, simplify+compile = true, neg. cuts … -> …
  assoc / await: compile = true, simplify+compile = true, neg. cuts … -> …
  interchange: compile = true, simplify+compile = true, neg. cuts … -> …
  nested arrow: compile = true, simplify+compile = true, neg. cuts … -> …
  rectangular function cut: compile = true, simplify+compile = true, neg. cuts … -> …
  mux + apply: compile = true, simplify+compile = true, neg. cuts … -> …
  negative control (SWITCH, wrong order) rejected: true
regressions: all pass (16 cases × 2 pipelines)
while SWITCH (rounds 0..8): halted = 255/256, pending = 1/256, P(+ ≤ 8) = 85/128, P(+ | returned) = 2/3, measured-sites P(+ ≤ 8) = 255/512
```

The decisive lines are `P(+) = 3/4, swapped sinks P(+) = 1/2` for both finite pipelines,
`regressions: all pass (16 cases × 2 pipelines)`, and `while SWITCH (rounds 0..8)` (`85/128 → 2/3`
coherent vs `255/512` with measured wait sites). "neg. cuts" counts the negative ports of cut
formulas in the Q-mode body: the hand-built SWITCH has three, the simplified one none; the
machine handles both.

### 2.4 Your first finite program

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
neg. cuts   : 0 (negative ports of cut formulas)
machine     : 10756 step(s)
IR nodes    : 10395
IR records  : 777
preparation : 0 qubit(s) in |0⟩ (consumed; no work register)
environment : 6 α input(s), 6 ζ sink(s)
flat        : 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
controls    : [(0, 0), (1, 10), (2, 8)] (number of controls, gate count)
```

Line by line: the program type; the source names of the parameters of `main`; the pipeline; the
number of negative ports of cut formulas in the compiled Q-mode body; the number of steps of the
stack machine; the size of the compiled instruction tree; its number of gate and permutation
records; the number of preparation qubits; the environment; the flat circuit; and the histogram
of control counts. The 18 gates are 10 singly controlled and 8 doubly controlled gates.

`--emit sim` ends with

```text
P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 3/4
```

which is the value derived in §1.5. Chapter 6 explains every output format in detail.

### 2.5 Your first `while` program

A program that contains `while` is compiled for a *horizon* of rounds `0 … R`, given by
`--rounds R`:

```sh
lake exe qifc examples/while_coin.qif   --rounds 6 --emit sim --input "0"
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"
lake exe qifc examples/while_switch.qif --rounds 2                # adaptive OpenQASM 3
lake exe qifc examples/while_switch.qif --rounds 1 --emit viz     # clock diagram
lake exe qifc examples/while_switch.qif --rounds 4 --emit stats
```

The simulator prints, for every round `r`, the probability of halting in that round, the
cumulative halting probability, the mass still pending, and the X-basis statistics of the
outputs, all exactly. For `while_switch.qif` on `|+⟩|0⟩` you will see the halting probabilities
`0, 1/2, 1/4, 1/8, …` and a cumulative probability of "halted and control in `+`" of
`1/2, 1/2, 5/8, 5/8, 21/32, 21/32, 85/128, 85/128` through rounds 1 to 8. The conditional state
given halting puts the control in `+` with probability exactly `2/3` at every even horizon.

In addition, `lake exe smoke` checks the `while` SWITCH summary through round 8, and
`QifProof/Test/While.lean` + `QifProof/While/CheckWhileClock.lean` verify all benchmark tables
inside the Lean kernel (`decide +kernel`).

### 2.6 The independent Python cross-checks

Two Python scripts are independent of the Lean code. They are not part of the trusted path.

**`python/qcqc_bridge.py`** is a hand dilation of the finite SWITCH, compiled by the earlier NumPy
prototype `python/qif_machine.py`, and compared against Kraus operators built independently. It
is a floating-point sanity check of the same construction:

```sh
python3 python/qcqc_bridge.py
```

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

The last line is the deliberately corrupted environment bookkeeping of §1.5.

**`python/check_while_clock.py`** simulates the SWAP clock with sparse exact arithmetic in
$\mathbb{Q}(\sqrt2)$ on hand-written dilations of the four `while` benchmarks, rounds 0 through 8.
In every round it asserts that the lazily extended list agrees with the fully unfolded one on all
positions (including the pending amplitudes), that the returned amplitude is the $z^r$
coefficient of the unfolded polynomial, that the returned and pending masses add up to 1, and
that the per-round masses match the closed-form source formulas:

```sh
python3 python/check_while_clock.py
```

```text
switch  rounds 0..8: returned 255/256, pending 1/256, returned and + 85/128
two     rounds 0..8: returned 247/256, pending 9/256, returned and + 55/64
nested  rounds 0..8: returned 201/256, pending 55/256
mixed   rounds 0..8: returned 1/2, pending 1/2
```

The same four lines are kernel theorems (`switch_totals_8`, `two_totals_8`, `nested_totals_8`,
`mixed_totals_8`, §7.7).

### 2.7 Troubleshooting

| Symptom | Cause and fix |
|---|---|
| `lake exe smoke` stops with a dyld error on macOS | an old toolchain; use the pinned Lean 4.36.0 (`elan` does this automatically from `lean-toolchain`) |
| `--emit viz` columns are misaligned | the terminal renders ambiguous-width characters (`●`, `○`, `⊕`, `α`, `ζ`) as double width; switch it to single width, or use `--emit svg` |
| `error: --input is only used by --emit sim` | `--input` is an option of the simulator only |
| `error: --width is only used by --emit viz` | `--width` is an option of the text diagram only |
| a `while` program prints a large pending mass | the horizon is too short; raise `--rounds R` (the pending mass after round `R` is exact, §5.11) |
| a `while` program whose loop never exits | this is allowed; the machine still progresses round by round (§5.11), and the pending mass stays positive |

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
| binder body separator (λ, `while`) | `.` | `=>` |
| pipe (postfix application) | `\|>` | `\|>` |
| punctuation | `( ) { } . = :` | same |
| dialect directive | `#dialect` | same |

- **Identifiers** start with an ASCII letter, `_`, or a Greek small letter other than `λ`, and
  continue with those characters, digits, `'` and subscript digits `₀`–`₉` (so `u'`, `α₁`, `ψ`,
  `t'` are identifiers).
- **Natural numbers** are decimal (`2`, `16`).
- **Comments** run from `--` to the end of the line.
- **Positions** in error messages are `line:column`, both 1-based, counted in Unicode code
  points.

Keywords: `def let in if then else qif embed meas true false fun while await expose assocL assocR
interch inj`. Type names: `Q`, `Bool`, `I`, `qreg`.

### 3.2 Program structure

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
```

- An optional `#dialect` directive comes first (comments may precede it). It selects the
  `then`-branch convention (§3.10). The command-line flag `--dialect` overrides it.
- A program is a sequence of definitions. Definitions are checked in order; each may use the
  earlier ones (definitions are acyclic; there is no general recursion). Every definition is
  **closed** (it may refer to earlier globals, gates and `I`, but has no free local variables)
  and is checked in C-mode.
- The entry point is `def main`. A program without it is rejected (`NoMain`). Defining a name
  twice is rejected (`DuplicateDef`).
- A type annotation `def f : T = …` is optional; types are inferred by unification. A binder whose
  type cannot be determined must be annotated (`AmbiguousType`).

### 3.3 Grammar

```text
type    ::= tprod (('⊸' | '-o') type)?
tprod   ::= tatom (('⊗' | '*' | '◁' | '<|') tprod)?          -- right-associative
tatom   ::= 'Q' | 'Bool' | 'I' | 'qreg' NAT | '(' type ')'    -- qreg k: k qubits

term    ::= term1 ('|>' postop)*                              -- '|>' has the lowest precedence
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'while' patatom ('.' | '=>') term1                -- measured loop (C-mode)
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
- The body of `λ` and of `while` extends as far to the right as possible (it is a `term1`).
- Tuples are right-nested: `(a ⊗ b ⊗ c)` is `(a ⊗ (b ⊗ c))`.

### 3.4 Types

| Surface type | Meaning | Ports $(T^+ / T^-)$ | Width |
|---|---|---|---|
| `Q` | qubit, the same as `qreg 1` | 1 / 0 | 1 |
| `qreg k` | register of `k` qubits (big-endian) | $k$ / 0 | $k$ |
| `Bool` | classical bit (C-mode only); dilated to a qubit | 1 / 0 | 1 |
| `I` | trivial system (unit), value `()` | 0 / 0 | 0 |
| `A ⊗ B` | tensor pair | concatenation | $w(A)+w(B)$ |
| `A ◁ B` | sequential pair (Q-mode values only) | concatenation | $w(A)+w(B)$ |
| `A ⊸ B` | linear function | $A^- B^+$ / $A^+ B^-$ | $w(B)-w(A)$ |

- **First-order (FO)**: no `⊸` anywhere in the type.
- **Bool-free (quantum)**: no `Bool` anywhere. Only Bool-free C-mode variables can be used inside
  `embed`.
- The state type `X` of a `while` must be first-order; it may contain `Bool` (for example a
  loop counter `Bool ⊗ Q`), but a loop whose type mentions `Bool` cannot itself be used inside
  `embed`.

### 3.5 Modes and `embed`

Every top-level definition is checked in C-mode. `embed { M }` checks `M` in Q-mode:

- variables bound in C-mode may be used inside `embed` only if their type is Bool-free
  (`BoolInQMode` otherwise);
- globals cannot be **instantiated** inside `embed` (`GlobalInQMode`): bind them outside first,
  `let f = Dz in embed { … f … }`;
- `meas`, `true`, `false` and the classical `if` are rejected inside `embed` (`MeasInQMode`,
  `BoolInQMode`);
- `while` is rejected inside `embed` (`WhileInQMode`): bind the loop outside first,
  `let f = F in embed { … f … }`, exactly like any other measuring channel;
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
leaves wires that the producer owes to the consumer. The machine carries them as side outputs
(§4.5); no closure ancilla is allocated.

#### `let`

```text
let x = M in N          -- elaborated as (λx. N) M
let (a ⊗ b) = M in N    -- tensor pattern
let () = M in N         -- consume a unit
let x : T = M in N      -- annotated
```

A `let` with a variable pattern is elaborated as a β-redex `(λx. N) M`. The simplifier removes
such redexes; without simplification, a `let` that binds a function is a higher-order cut, which
is why `examples/switch.qif --no-simplify` reports negative cut ports (§6.6).

#### Pairs

`(M ⊗ N)` builds a tensor pair in either mode. `(M ◁ N)` builds a sequential pair (Q-mode only).

#### `let h ◁ q` (Q-mode)

```text
let h ◁ q = M in (N₁ ◁ N₂)
```

`M : A ◁ B` is destructured into `h : A` and `q : B`. The body must literally be a `◁`-pair;
`h` may be used only in `N₁` and `q` only in `N₂` (`SeqBinderMisuse` otherwise). This is the
only way to work *under* a pending control. Internally it is the `letSeq` constructor of
`docs/seq-progress.tex`: two independent clients, one for each stage (§4.8).

#### Quantum conditional `qif` (Q-mode)

```text
qif c then T else E           -- c : Q, T and E : P, result P ◁ Q (dialects new and lics)
```

Both branches must have the same type and consume exactly the same linear variables
(`BranchResourceMismatch` otherwise). Which branch is selected by `|1⟩` depends on the dialect
(§3.10). In the `qcqc` dialect the result is `Q ⊗ P` and must be first-order.

#### Classical conditional `if` (C-mode)

```text
if b then T else E            -- b : Bool, T and E : A with A first-order
```

The result must be first-order (`HigherOrderCif` otherwise; use `qif` for higher-order control).
Both branches must consume the same linear variables.

#### Measurement and classical values (C-mode)

`meas : Q ⊸ Bool` measures in the computational basis. `true`, `false : Bool`. A fair coin is
`meas (H |0⟩)`.

#### Kets

`|0⟩`, `|1⟩ : Q` in both modes. In Q-mode, `|0⟩` is a zero extension of the empty register (it
becomes one preparation qubit of the compiled circuit) and `|1⟩` is `X |0⟩`.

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

`Sdg` and `Tdg` are *named gates of the source alphabet*, written by the programmer. The compiler
itself never produces an adjoint of anything: every gate of the output is one of these names,
applied forward (`Qif.compileQ_gates`).

#### Injections

`inj n N : qreg n ⊸ qreg N` (requires `n ≤ N`) adjoins `N − n` fresh qubits in `|0⟩` to an
`n`-qubit register: it embeds the register into the first $2^n$ basis states of an `N`-qubit
register. It is an isometry. The preparation pass (§4.4) turns each injection into a closure over
`N − n` preparation qubits `z₀, z₁, …`, which appear as `zero` wires of the circuit.

#### Postfix structural operators (Q-mode)

`M |> await`, `M |> expose`, `M |> assocL`, `M |> assocR`, `M |> interch`, or in prefix form
`await M`, etc. Their types are listed in §1.2. `await` needs a first-order left component;
`expose` needs a first-order tail (`PrematureAwait` otherwise). The associations and `interch`
have no side condition.

```text
-- await: apply the pending function first, then release      (Q ◁ Q  becomes  Q ⊗ Q)
let h ◁ q = qif c then X else H in (h x ◁ q) |> await

-- assocR on  t : (Q ⊸ Q) ◁ (Q ◁ Q)                            (result ((Q ⊸ Q) ◁ Q) ◁ Q)
t |> assocR

-- expose on  λy. qif y then X else I : Q ⊸ ((Q ⊸ Q) ◁ Q)      (result (Q ⊸ (Q ⊸ Q)) ◁ Q)
(λy. qif y then X else I) |> expose
```

The associations need no condition on the left component: `assocR` above regroups a pending
*function* together with a control, which is exactly the situation of trace I in §4.13.

#### Type annotations

`(M : T)` anywhere; `λ(x : T). …`; `let x : T = … in …`; `def f : T = …`;
`while (x : T) => …`.

### 3.7 The measured loop `while`

#### Syntax and typing

```text
while (x : X) => S            -- annotated state
while x => S                  -- state type inferred
while (a ⊗ b) => S            -- the state is destructured by a pattern
```

The typing rule is

$$
\frac{\Gamma\,;\,x:X\vdash_C S:\mathsf{Bool}\otimes X\qquad X\ \text{first-order}}
     {\Gamma\,;\,\varnothing\vdash_C \mathsf{while}(x.S):X\multimap X}
$$

- `while` is a **C-mode** construct (`WhileInQMode` inside `embed`).
- The state `X` must be **first-order** (`HigherOrderWhile` otherwise). The body may use
  higher-order code, `qif` (inside `embed`), measurements and nested loops internally; only the
  state that survives from one iteration to the next must be first-order.
- The body is **closed** except for the state variable and the global definitions:
  it may not capture a linear variable of the enclosing scope (`WhileCapture`). All
  linear information shared with a later iteration must travel in the state.
- The body must return `Bool ⊗ X` (a `TypeMismatch` with the message
  "the body of while (must return Bool ⊗ state)" otherwise).

#### Meaning

A call of the resulting function `X ⊸ X` starts the body with the supplied state. The body
returns a flag and a new state:

| Flag | Effect |
|---|---|
| `false` | exit; the new state is the result |
| `true` | run a fresh copy of the body on the new state |

The final test counts as a step: a loop that exits immediately still enters its body once and
costs one round (§5.2). A *pre-test* loop is written by testing first inside the body and
returning the unchanged state on the `false` branch:

```text
-- "while (cond) do X": test, and only then act
def PreTest : Q ⊸ Q =
  while x =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)
```

Each instantiation of a global loop is an independent instance with its own environment (its own
coins). A loop bound once with `let f = F in …` is **one logical instance**: if it is used in
both arms of a `qif`, both arms refer to the same instance and share its records (§5.5).

#### Examples

The single loop (`examples/while_coin.qif`):

```text
def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then
      (true ⊗ X x)
    else
      (false ⊗ x)

def main : Q ⊸ Q = λu. F u
```

On `|0⟩`, `F` halts in round `k + 1` with probability $2^{-(k+1)}$, having applied $X^k$; in the
limit the output is $\tfrac23|0\rangle\langle0| + \tfrac13|1\rangle\langle1|$.

The SWITCH of a loop (`examples/while_switch.qif`) is the program of §1.1. Two independent loops
under a SWITCH (`examples/while_two.qif`):

```text
def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def G : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ Z x) else (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  let g = G in
  embed {
    let h ◁ q =
      qif c then (λy. f (g y)) else (λy. g (f y))
    in (h x ◁ q)
    |> await
  }
```

Nested loops (`examples/while_nested.qif`), using the unannotated binder:

```text
def inner : Q ⊸ Q =
  while x =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊸ Q =
  while t =>
    let t' = inner t in
    if meas (H |0⟩) then (true ⊗ t') else (false ⊗ t')
```

Every iteration of the outer loop instantiates `inner` afresh (a global used inside the body is
allowed; capturing a *linear* variable is not). Entering the outer body costs one round and
entering `inner` at least one more, so nothing halts in rounds 0 and 1.

### 3.8 Linearity

Every variable is linear: it must be used **exactly once** (`LinearUnused`, `LinearDuplicate`).
There is no copying of quantum data. Globals are the only reusable names; each use of a global
is a fresh instance with its own environment wires.

In `qif` and `if`, both branches must use the same set of linear variables. Resources are
compared by unique binding IDs and types, not by syntactic order: the two branches may mention
them in different orders (`Qif.Frontend.Test.branch_order_irrelevant`).

The body of a `while` uses exactly its state variable linearly (it is consumed by the body and a
new state is returned); it captures no other linear variable.

### 3.9 Elaboration

Elaboration runs two passes over the parsed program (`Qif/Frontend/Elab.lean`):

1. **Inference.** Name resolution, fresh binder IDs, mode checking, first-order unification of
   types with metavariables, linear usage sets, branch-resource equality, the shape of
   `let h ◁ q`, the dialect's arm order, and the `while` side conditions (C-mode, closed body,
   first-order state, body type `Bool ⊗ X`).
2. **Construction.** An intrinsically typed `Term m Γ a` is built. Contexts are kept in a
   canonical order (decreasing binder ID), so a freshly bound variable is always at the head;
   context **splits** (`Split Γ Γ₁ Γ₂`, which variables go to which premise) are computed as
   merges of sorted lists, and **exchanges** are synthesised where needed. Both arms of a `qif`
   receive literally the same ordered context. The side conditions (first-order `await`,
   `expose` and `if`, Bool-free `embed`, first-order `qcqc` `qif`, first-order `while` state)
   are checked again here.

The user never writes splits or exchanges; the elaborator synthesises them all.

### 3.10 Dialects and the `then`-branch convention

The internal representation of a quantum conditional is `mux(c, arm₀, arm₁) : P ◁ Q`, where
`arm₀` is selected by `|0⟩` and `arm₁` by `|1⟩`. The two source papers disagree on what `then`
means, so the dialect is an explicit choice, never inferred from types.

| Dialect | Select with | `qif c then t else e` elaborates to | Result type | Restriction |
|---|---|---|---|---|
| `new` (default) | `#dialect new` or `--dialect new` | `mux(c, e, t)`: `then` is `\|1⟩` (as in the QC-QC arXiv paper) | `P ◁ Q` | none |
| `lics` | `#dialect lics` or `--dialect lics` | `mux(c, t, e)`: `then` is `\|0⟩` (as in the LICS paper) | `P ◁ Q` | none |
| `qcqc` | `#dialect qcqc` or `--dialect qcqc` | `swap(await(mux(c, e, t)))` | `Q ⊗ P` (control first) | `P` first-order (`DialectError`) |

Resolution: the `--dialect` flag if given, else the file's `#dialect` directive, else `new`.
The classical `if` and `while` are the same in all dialects (`then` is `true`; the flag `true`
continues a loop).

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

### 3.11 Error catalog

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
| `WhileInQMode` | `while` inside `embed` |
| `HigherOrderWhile` | a `while` whose persistent state is not first-order |
| `WhileCapture` | a `while` body that captures a linear variable of the enclosing scope |
| `TypeMismatch` | unification failure ("…: expected T, but got U"), a malformed type, `inj n N` with `n > N`, or a `while` body that does not return `Bool ⊗ X` |
| `AmbiguousType` | a binder whose type cannot be inferred ("add a type annotation") |
| `DialectError` | unknown dialect, or a higher-order `qif` in the `qcqc` dialect |
| `DuplicateDef` | a name defined twice |
| `NoMain` | "the program has no `def main`" |
| `InternalError` | an internal invariant failed (should not happen) |

#### The rejected examples in `examples/bad/`

Each file below is rejected; the message shown is the output of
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

#### Rejections of `while`

The negative `while` examples in `examples/bad/` produce the following errors when compiled with
`lake exe qifc`:

**`examples/bad/while_capture.qif`** (`WhileCapture`)

```text
-- WhileCapture: a loop body may use only its state (and globals); u is an outer variable.
def main = λ(u ⊗ x). (while (y : Q) => if meas u then (true ⊗ y) else (false ⊗ y)) x
```

```text
error: 2:48: WhileCapture: the body of while may use only its state variable (and globals), but it uses 'u' : Q (bound at 2:14); a loop body is repeated, so it cannot capture an outer linear variable: pass it through the state instead
```

**`examples/bad/while_higher_order.qif`** (`HigherOrderWhile`)

```text
-- HigherOrderWhile: the state of a loop must be first-order data (here Q ⊸ Q).
def main = while (f : Q ⊸ Q) => (false ⊗ f)
```

```text
error: 2:12: HigherOrderWhile: the state of while must be first-order (while-progress rule (1): x : X with X first-order), but it has type Q ⊸ Q; a loop cannot iterate a function
```

**`examples/bad/while_in_embed.qif`** (`WhileInQMode`)

```text
-- WhileInQMode: while is a C-mode construct; bind the loop outside embed { … }, e.g.
-- let f = while … in embed { … f … }.
def main = λx. embed { (while (y : Q) => (false ⊗ y)) x }
```

```text
error: 3:25: WhileInQMode: while is a C-mode construct and cannot be used inside embed { … }; bind the loop outside first, e.g. let f = while … in embed { … f … }
```

A `while` body that does not return `Bool ⊗ state` (e.g. `def main = while (x : Q) => X x`,
checked by `Qif.While.Test.reject_body_type`) raises `TypeMismatch`. The fix for `WhileCapture`
is to make the captured variable part of the state, so that the loop
has type `Q ⊗ Q ⊸ Q ⊗ Q` and every iteration hands it on explicitly:

```text
def main = while (p : Q ⊗ Q) =>
  let (c ⊗ x) = p in
  if meas (H |0⟩) then (true ⊗ CX (c ⊗ x)) else (false ⊗ (c ⊗ x))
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

### 3.12 Example gallery

| File | Program | Type |
|---|---|---|
| `examples/switch.qif` | the SWITCH of a Z- and an X-dephaser (default dialect) | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_ascii.qif` | the same, in ASCII syntax | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/switch_lics.qif` | the same, in the `lics` dialect | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/choose_gate.qif` | coherently choose `X` (control `\|1⟩`) or `H` (control `\|0⟩`) | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/qcqc_choose.qif` | first-order `qif` in the `qcqc` dialect | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/dephase.qif` | measure and re-prepare: `λu. if meas u then \|1⟩ else \|0⟩` | `Q ⊸ Q` |
| `examples/bell.qif` | `embed { CX (H \|0⟩ ⊗ \|0⟩) }` | `Q ⊗ Q` |
| `examples/while_coin.qif` | a fair-coin loop that applies `X` while the coin says continue | `Q ⊸ Q` |
| `examples/while_switch.qif` | the SWITCH of that loop with `Z` | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/while_two.qif` | the SWITCH of two independent loops | `(Q ⊗ Q) ⊸ Q ⊗ Q` |
| `examples/while_nested.qif` | an outer coin loop that calls an inner loop every iteration | `Q ⊸ Q` |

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

The ASCII form of the loop: `def F : Q -o Q = while (x : Q) => if meas (H |0>) then (true * X x) else (false * x)`.

---

## 4 The dagger-free finite machine

This chapter follows a finite program through the compiler. The machine part (§4.4–§4.12) is the
construction of `docs/seq-progress.tex`, implemented in `Qif/Machine/` and proved in
`QifProof/Machine/`. Equation numbers (1)–(11) refer to that note.

### 4.1 The pipeline

| Pass | Input → output | Lean | Verified by |
|---|---|---|---|
| 1. Elaboration | source text → typed derivation `Term .c [] A` | `Qif.Frontend.elabProgram` | kernel tests in `QifProof/Test/Frontend.lean` |
| 2. Dilation | C-mode derivation → Bool-free Q-mode derivation over `Γ♯, α⃗ : Q, ζ⃗ : Q ⊸ I` | `Qif/Dilate.lean` | `Qif.dilate_typed`, `Qif.dilate_quantum`, `Qif.cpm_eq_dilate` |
| 3. Simplification (optional) | Q derivation → Q derivation, same boundary | `Qif/Simplify.lean` | `Qif.denoteQ_simplify` |
| 4a. Preparation | Q derivation → balanced, injection-free derivation over `p` zero qubits | `Qif/Machine/Prep.lean` | `QifProof/Machine/PrepSem.lean` |
| 4b. Normalisation | balanced derivation → plan, on the stack machine | `Qif/Machine/Rules.lean`, `Stack.lean` | `Qif.Runs.sound`, `Qif.normalize_runs`, `Qif.State.step_deterministic` |
| 4c. Read-back | plan → forward instruction list `Circ k` → typed circuit | `Qif/Machine/Circ.lean` | `Qif.Circ.denote_toCircuit`, `Qif.compileQ_sem` |
| 5. Flat lowering | typed circuit → flat qubit circuit | `Qif/Circuit/Lower.lean` | `Qif.lower_denote_eq`, `Qif.compileQ_lower` |

`Qif.compileQ` is passes 4a–4c; `Qif.pipeline` is passes 2–4 for a C-mode program. The printers of
chapter 6 read the flat circuit.

### 4.2 Dilation

Dilation (`Qif/Dilate.lean`) translates a C-mode derivation into a pure Q-mode derivation with
extra free variables: environment inputs `α : Q`, prepared in `|1⟩`, and environment sinks
`ζ : Q ⊸ I`, traced out at the end. The translation of each construct:

| Construct | Dilation |
|---|---|
| `meas u` | `CX` from `u` into a fresh `α`; the copy is fed to a fresh `ζ`; `u` represents the `Bool` |
| `true`, `false` | the kets `\|1⟩`, `\|0⟩` |
| `if b then t else e` | a `mux` on `b` over the two translated branches, padded to the same environment ports; the first-order result is awaited and the control is sent to a fresh `ζ` |
| global `D` | the translated body of `D` with a fresh block of `α`/`ζ` per instantiation |
| `embed { M }` | `M` itself (it is already Q-mode) |

Environment positions are allocated **positionally**: every premise gets a fresh block, every
instantiation of a global its own block, and a variable bound once and used in both arms of a
`mux` refers to the same positions in both arms. Nothing is ever renumbered afterwards. This is the
mechanism behind the 3/4 of §1.5, and the same principle, lifted to logical calls, is behind the
2/3 of §1.7.

### 4.3 Simplification

Before compilation the optional simplifier (`Qif/Simplify.lean`) applies, left to right,

```text
let h ◁ q = mux(c, t, e) in (h x ◁ q)   →   mux(c, t x, e x)
```

followed by β-reduction of the resulting redexes. The conditions are that the resources of `x`
are disjoint from those of `c`, `t`, `e`, that `q` is returned unchanged, and that the two copies
of `x` use the same resources. Restricting both sides to each control basis state yields the same
application, so the linear maps agree on superpositions. A size budget (`--budget N`, default
4096) bounds the work; when it is exceeded the original subtree is kept and compiled by an
ordinary cut, so compilation never depends on whether the optimisation succeeds. Substitution is
positional and never renumbers environment wires. `Qif.denoteQ_simplify` proves that the pure
semantics is preserved for every budget.

On the SWITCH, simplification removes all three negative cut ports of the hand-built term; both
pipelines lower to the same 8-qubit, 18-gate circuit.

### 4.4 The preparation pass

The machine works on **balanced** derivations: $w(\Gamma) = w(A)$ at every judgement. Register
injections break the balance (an injection adjoining $r$ zeros has width $r$ more on its output
than on its input), so they are removed first.

At a judgement $\Gamma \vdash A$ put $p = w(A) - w(\Gamma)$. An injection adjoining $r$ zeros
contributes $r$; disjoint premises add their counts; a choice adds the guard count to one arm
count (both arms have the same count, since they have identical judgements); every other leaf
contributes zero. Induction gives $p \ge 0$. The pass threads $p$ fresh variables
`t.zctx` after the context, in this order, sharing the arm block between alternatives, and
replaces each injection `inj k K` by the closure

```text
λx. cast(z₁ ⊗ ⋯ ⊗ z_{K−k} ⊗ x)
```

over its assigned variables. This preserves the meaning on inputs where the new variables are
`|0⟩`, and afterwards every subterm is balanced. In the compiled circuit the variables are the
**preparation qubits** `z₀, z₁, …`: they are inputs initialised to `|0⟩` and *consumed* by the
circuit (they become program or sink outputs).

| Program | Preparation qubits | Lean |
|---|---|---|
| `x : Q ⊢ inj 1 2 x : qreg 2` | 1 | `Qif.Test.SeqProgress.injEx_zero` |
| `examples/bell.qif` (`CX (H \|0⟩ ⊗ \|0⟩)`) | 2: the circuit is `h; cx` on `z0, z1` | `--emit stats` |
| `examples/switch.qif` | 0 | `--emit stats` |

### 4.5 Machine data: values and plans with side outputs

The machine manipulates two kinds of data, both indexed by a type $A$ and two natural numbers.

- $V_A(n, e)$, a **value**: $n$ input wires and $e$ ordered **side outputs**.
- $T_A(n, e)$, a **plan**: a finite computation that ends in a value of the same indices.

Both satisfy the balance equation

$$
n = w(A) + e \qquad\text{(1), equivalently } n - e = w(A).
$$

Side outputs are physical wires. They are not accessible to the source client of $A$; their
positions are recorded in the machine type. A value of negative width is therefore perfectly
possible: it simply has more side outputs than inputs. In Lean the invariant is
`Qif.Val.inv : n + A.neg = A.pos + e` (and likewise `Plan.inv`, `Env.inv`).

**Value forms.**

| Type | Value | Indices |
|---|---|---|
| $I$ | the empty value | $(0, 0)$ |
| a qubit | a wire | $(1, 0)$ |
| $A \otimes B$ | a pair of values | inputs added, side lists concatenated in pair order |
| $A \multimap B$ | code with an environment: a source closure, a primitive gate, an exposed closure, or a formal input closure | any $(n, e)$ with (1) |
| $A \triangleleft B$ | a pair of plans $\langle L \mid R\rangle$, $L : T_A(n, m)$, $R : T_B(m, e)$ | $(n, e)$ (3) |

A function value $f : V_{A\multimap B}(n, e)$ has the **application interface**

$$
v : V_A(d, r) \;\longmapsto\; \mathsf{apply}(f, v) : T_B(n + d,\, e + r) \qquad (2).
$$

In a sequence value $\langle L \mid R\rangle$, all wires required by the second stage arrive from
the first stage: an independent input of the second stage is carried unchanged through the first,
and the two formal copies of the $m$ middle ports are identified by position.

The Lean datatype (`Qif/Machine/Data.lean`) is `Val : Ty → Nat → Nat → Type` with constructors
`unit`, `bitw`, `wire k`, `pair`, `seqv L R`, `lam t h ρ` (a source closure with its environment),
`prim g` (a gate), `castv` (a register regrouping), `exposed hF f he` (the closure $h_f$ of
§4.8), and `formal A B : Val (A ⊸ B) (A.neg + B.pos) (A.pos + B.neg)` (the formal function
variable used by quoting, §4.9).

**Plan constructors.** An instruction list $P$ on $k$ wires is written $P : k \to k$.

| Plan | Premise | Result |
|---|---|---|
| $\mathsf{ret}(v)$ | $v : V_A(n, e)$ | $T_A(n, e)$ |
| $\mathsf{pre}(P, T)$ | $P : n \to n$, $T : T_A(n, e)$ | $T_A(n, e)$ |
| $\mathsf{post}(T, P)$ | $T : T_A(n, e)$, $P : e \to e$ | $T_A(n, e)$ |
| $\mathsf{keep}_k(T)$ | $T : T_A(n, e)$ | $T_A(n + k, e + k)$ |
| $\mathsf{case}(T_0, T_1)$ | $T_i : T_A(n, e)$ | $T_A(n + 1, e + 1)$ |

`keep` passes the last $k$ inputs to the last $k$ side outputs. `case` uses the **last input as
its control and passes it to the last side output**: the control of a `qif` is just a wire that
goes in and comes out. `case` is an internal node; only reading a plan emits a controlled
first-order list. `post` acts exclusively on the side outputs. In Lean,
`Plan : Ty → Nat → Nat → Type` has constructors `ret`, `pre`, `post`, `keep`, `case`, and
`Plan.seqOk` records the well-formedness of the lists.

**Environments.** An environment assigns a value to every variable of a context. Its physical
inputs are concatenated in context order and its side lists separately; `Env.split` and
`Env.exch` implement the context splits and exchanges of the derivation.

### 4.6 Linear binding

A **client** $K$ of type $A \to B$ has additional input width $d$ and additional side width $f$.
On any $v : V_A(n, r)$ it produces a plan $T_B(n + d, r + f)$; in particular the client is
*uniform* in the incoming side list $r$. Binding a plan $T : T_A(n, e)$ to $K$ gives
$\mathsf{bind}(T, K) : T_B(n + d, e + f)$, by structural recursion on the plan:

$$
\begin{aligned}
 \mathsf{bind}(\mathsf{ret}(v),K)&\to K(v),\\
 \mathsf{bind}(\mathsf{pre}(P,T),K)&\to\mathsf{pre}(P\otimes\mathsf{id}_d,\mathsf{bind}(T,K)),\\
 \mathsf{bind}(\mathsf{post}(T,P),K)&\to\mathsf{post}(\mathsf{bind}(T,K),P\otimes\mathsf{id}_f),\\
 \mathsf{bind}(\mathsf{keep}_k(T),K)&\to\mathsf{keep}_k(\mathsf{bind}(T,K)),\\
 \mathsf{bind}(\mathsf{case}(T_0,T_1),K)&\to\mathsf{case}(\mathsf{bind}(T_0,K),\mathsf{bind}(T_1,K)).
\end{aligned}
\qquad (4)
$$

In the last two lines the bypass or guard is routed past $d$ on input and back before $f$ on
output. The two copies of $K$ act on the same additional positions in alternative arms. Induction
on the plan proves both the index claim and termination for a total client.

**Pairing.** $T \boxtimes U$ binds $T$, then $U$, and returns the pair of the two received values
(exchanging the lists where the second binding requires it). It adds both indices and never
requires the components to be first-order.

### 4.7 The splitting lemma

> **Splitting lemma (5).** If $T : T_{A\triangleleft B}(n, e)$, then a structural recursion
> returns $L : T_A(n, m)$ and $R : T_B(m, e)$ with
> $$m = n - w(A) = e + w(B) \ge 0,$$
> and their composite $\langle L \mid R\rangle$ denotes $T$.

For a unary constructor let $(L, R) = \mathsf{split}(T)$; for `case` put
$(L_i, R_i) = \mathsf{split}(T_i)$. Then

$$
\begin{aligned}
 \mathsf{split}(\mathsf{ret}(\langle L\mid R\rangle))&\to (L,R),\\
 \mathsf{split}(\mathsf{pre}(P,T))&\to (\mathsf{pre}(P,L),R),\\
 \mathsf{split}(\mathsf{post}(T,P))&\to (L,\mathsf{post}(R,P)),\\
 \mathsf{split}(\mathsf{keep}_k(T))&\to (\mathsf{keep}_k(L),\mathsf{keep}_k(R)),\\
 \mathsf{split}(\mathsf{case}(T_0,T_1))&\to(\mathsf{case}(L_0,L_1),\mathsf{case}(R_0,R_1)).
\end{aligned}
\qquad (5)
$$

The last line uses exactly one control wire: it is last among the inputs of the left stage, last
on the middle boundary and last among the final side outputs. The control is passed through both
stages in succession.

*Why it works.* At a return the only possible value is a sequence pair; its actual middle list
witnesses nonnegativity, and (1) forces its length. `pre` and `post` leave the middle list
unchanged; `keep` adds $k$ to both the incoming and middle lists. In the `case` line both
branches have the same input width $n_0$ and the same type, so both middle widths are
$n_0 - w(A)$, even if the branches contain different closures, permutations or nested cases;
adding the through bit gives $(n_0 + 1) - w(A)$. The construction never needs a test for a
negative machine width. For meaning, write $L \star R$ for feeding the side outputs of $L$ to $R$;
then

$$
\mathsf{case}(L_0, L_1) \star \mathsf{case}(R_0, R_1) = \mathsf{case}(L_0 \star R_0,\, L_1 \star R_1),
$$

and the other identities are disjoint wiring and composition.

In Lean the middle width is `mid A n = n + A.neg − A.pos`, and the reply of the `split` command
has type `Plan A n (mid A n) × Plan B (mid A n) e`.

### 4.8 The structural rules

Eliminators first bind the principal plan using (4); their displayed arguments are values. Write
$[L \mid R]$ for $\mathsf{ret}(\langle L \mid R\rangle)$.

**Association in either direction (6).**

$$
\begin{aligned}
 \mathsf{assocL}(\langle P\mid T\rangle)&\to [L\mid [R\mid T]] &&\text{where }(L,R)=\mathsf{split}(P),\\
 \mathsf{assocR}(\langle L\mid P\rangle)&\to [[L\mid R]\mid T] &&\text{where }(R,T)=\mathsf{split}(P).
\end{aligned}
$$

Both rules bracket the same three-stage execution. For `assocR`, if $L : T_A(n, m)$ and
$P : T_{B\triangleleft C}(m, e)$, the lemma gives $R : T_B(m, k)$ and $T : T_C(k, e)$, and the inner
return has type $T_{A\triangleleft B}(n, k)$. **No assumption on the type of $A$ occurs**: the
left component may be a pending function, the context may be higher-order.

**Sequence introduction (7) and interchange.** For $T : T_A(n, e)$ and $U : T_B(d, f)$,

$$
[\mathsf{keep}_d(T) \mid \mathsf{keep}_e(U)].
$$

The middle list contains the side outputs of $T$ and all $d$ inputs of $U$; permute so that $U$
receives its inputs, and return the side outputs in order $e, f$. For interchange,
$\mathsf{interch}(\langle L\mid R\rangle, \langle M\mid N\rangle) \to [L \boxtimes M \mid R \boxtimes N]$;
the middle list is the concatenation of the two original lists.

**`letSeq`: two independent clients (8).** For `let h ◁ q = t in (M ◁ N)`, let $K : A \to C$
(the client for `M`) have extra inputs $d$ and sides $f$, and $H : B \to D$ (the client for `N`)
have extra inputs $u$ and sides $v$. On $\langle L \mid R\rangle$ with middle width $m$ and final
side width $e$, return

$$
[\mathsf{keep}_u(\mathsf{bind}(L,K)) \mid \mathsf{keep}_f(\mathsf{bind}(R,H))].
$$

The middle list is $m, f, u$; the second stage uses $m, u$ and passes $f$ unchanged; the final
sides are arranged as $e, f, v$, then follow the source context split. This works even when the
left body passes its variable as an argument to a higher-order function.

**`expose` (9).** Let $F$ be first-order, $b = w(F)$, and let $\mathsf{read}_F$ turn a plan
$T_F(m, d)$ into a first-order list $m \to b + d$. Given $f : V_{X\multimap(A\triangleleft F)}(n, e)$,

$$
\mathsf{expose}(f) \to [\mathsf{ret}(h_f) \mid J], \qquad
h_f : V_{X\multimap A}(n,\, e + b), \qquad J : T_F(e + b, e).
$$

The middle order is $e, b$. $J$ quotes $F$ from the last $b$ wires and carries the first $e$ as
sides. All input positions of $f$ belong to the new closure, and no input for $X$ is supplied yet.
When an argument $v : V_X(d, r)$ arrives, $h_f$ runs four fixed steps:

$$
\begin{aligned}
 P&=\mathsf{apply}(f,v) &&: T_{A\triangleleft F}(n+d,\,e+r),\\
 (L,R)&=\mathsf{split}(P) &&: T_A(n+d,\,k)\times T_F(k,\,e+r),\\
 D&=\mathsf{read}_F(R) &&: k\to b+e+r,\\
 \mathsf{apply}(h_f,v)&=\mathsf{post}(L,\pi\circ D) &&: T_A(n+d,\,e+b+r),
\end{aligned}
$$

with $k = b + e + r$ and $\pi$ sending $b, e, r$ to $e, b, r$. $D$ operates only on $L$'s side
interface and never on the result of type $A$. The first-order condition on $F$ is exactly what
guarantees that the right plan needs no extra negative inputs. **A negative-width closure has a
positive side list**: this is how `expose` becomes an ordinary closure constructor.

**`await`.** For $\langle L \mid R\rangle : F \triangleleft B$ with $F$ first-order, read $L$ to a
list $n \to b + m$ and prefix it to $\mathsf{ret}(\mathsf{quote}_F) \boxtimes R$ on the $b, m$
output positions. The result is a plan for $F \otimes B$ with the original side list. Here the
first-order condition is on the left, so every input needed to read $L$ is available before $R$
runs.

**Choice (10).** Bind the guard first; its value is a single wire $c$ with zero sides. Inside this
client evaluate both arms $T_0, T_1 : T_A(n, e)$ in the identical arm environment, in that order,
and return

$$
[\mathsf{case}(T_0, T_1) \mid J_Q], \qquad J_Q : T_Q(e + 1, e).
$$

The middle list contains the $e$ arm sides followed by $c$; $J_Q$ quotes the final wire and passes
the other $e$ to the sides. Neither arm is selected by inspecting data.

### 4.9 The boundary: quote and read

For every type, a formal variable $\mathsf{quote}_A : V_A(a^+, a^-)$ and a read-back

$$
\mathsf{read}_A : T_A(n, e) \longrightarrow \{\text{first-order lists } n + a^- \to a^+ + e\}
\qquad (11)
$$

are defined by induction on the type, with an inner induction on the plan for read-back. The
negative ports are ordinary inputs for reading and ordinary side outputs for quoting.

- **Quoting.** The empty value and a wire for unit and qubit; pairs of quotes for tensor; the
  value of (7) on the two quotes for sequence. For $A \multimap B$, a formal closure on
  $A^- B^+$: applied to $v : V_A(d, r)$, it runs $\mathsf{read}_A(\mathsf{ret}(v))$ on $d, A^-$
  (giving $A^+, r$), returns $\mathsf{quote}_B$ on the reserved $B^+$, and forwards $A^+, r$ by
  `keep`, with the side list in order $A^+, B^-, r$. This implements the identity linking of the
  formal function variable.
- **Reading a return.** Unit and qubit by identity; pairs componentwise on their negative
  inputs; a sequence $\langle L \mid R\rangle$ by running $\mathsf{read}_A(L)$ on $n, A^-$,
  retaining $A^+$, then $\mathsf{read}_B(R)$ on $m, B^-$; a function by
  $\mathsf{read}_{A\multimap B}(\mathsf{ret}(f)) = \mathsf{read}_B(\mathsf{apply}(f, \mathsf{quote}_A))$
  with the boundary permutation from $n, A^+, B^-$ to $A^-, B^+, e$.
- **Reading the other constructors.** Thread negative inputs past a prefix and positive outputs
  past a suffix; `keep` is the identity on the bypassed positions; for `case`, read both subplans
  and guard their lists by the same through bit, performing any branch-specific layout
  permutation under that guard.

> For an open term, use `quote` on its context and (11) on its result. For a sink `Q ⊸ I` the
> quote has **zero inputs and one side output**; its application forwards its argument to that
> output. This is why environment sinks become physical output wires.

In Lean, `quote` is the pure function `Val.quote` (with `Env.quote` for contexts), and the reply of
the `read` command has type `Circ (n + A.neg)`.

### 4.10 Evaluation of source terms

`eval(t, ρ)` is a deterministic recursion on the source derivation; the returned plan uses
precisely the inputs and sides of the environment $\rho$.

- A variable returns its value; unit returns the empty value; a lambda returns its body and
  environment as a closure (a closure body is data until application).
- Application binds the function plan, binds the argument plan and invokes (2). Applying a source
  closure enters its body with the received value in position zero, routing the argument sides
  after the captured sides.
- Tensor uses $\boxtimes$; a pair elimination binds the producer and evaluates the body in the
  extended environment; exchange is a relabelling of both lists.
- A named gate returns a closure with no captures. On a first-order argument value it reads
  $\mathsf{ret}(v)$, runs the named instruction on the ordinary positions and quotes the output,
  carrying the side wires of $v$ untouched (a prefix with a `keep` node for the sides).
- Choice uses (10); sequence introduction uses (7); the unary structural constructors and `letSeq`
  bind the principal plan and use the rules of §4.8.

### 4.11 The commands and the stack machine

The paper decomposes evaluation into six commands. The Lean implementation
(`Qif/Machine/Rules.lean`, `Qif/Machine/Stack.lean`) uses the same six operations, with quoting
as a pure function and one extra command for handing a value to a client:

| Paper | Lean command | Reply |
|---|---|---|
| $\mathsf{eval}(t, \rho)$ | `eval` | a plan `Plan A n e` over the environment's lists |
| $\mathsf{apply}(f, v)$ | `ap` | `Plan B (d + n) (r + e)` |
| $\mathsf{bind}(T, K)$ | `bind` | the bound plan (4) |
| (client call $K(v)$) | `invoke` | the plan produced by a client on a received value |
| $\mathsf{split}(T)$ | `split` | `Plan A n (mid A n) × Plan B (mid A n) e` |
| $\mathsf{quote}_A$ | `Val.quote` (a function, not a command) | the formal value |
| $\mathsf{read}_A(T)$ | `read` | a forward instruction list `Circ (n + A.neg)` |

A **client** is a suspended continuation of an eliminator; the Lean `Client` type has thirteen
forms: `appArg`, `appFun`, `pairL`, `pairR`, `letUnit`, `letPair`, `letSeq`, `await`, `expose`,
`assocL`, `assocR`, `interch` and `mux`. Rule helpers in `Rules.lean` (`keepBind`, `caseBind`,
`gateApply`, `castApply`, `formalApply`, `exposeApply`, `pairRead`, `seqRead`, `arrowRead`,
`letSeqVal`, `awaitPlan`, `exposeVal`, `muxPlan`) implement the individual equations.

A rule is written `Prog α := ret a | call c k`: either an answer, or a subcall to command `c`
with a continuation `k`. The stack machine (`State.step` in `Stack.lean`) has four kinds of
transitions, mirroring the frame discipline $[H; g; D]$ of the paper:

| Configuration | Step |
|---|---|
| `run (ret a)` with frame `k` on the stack | answer `a` to the frame |
| `run (call c k)` | push the frame `k`, run the rule of `c` |
| answer `a` with frame `k` on top | pop the frame and run `k a` |
| answer `a` with empty stack | final: no step (`step = none`) |

The top-level program is

```text
normalize t := call (eval t.prep _ (Env.quote (Γ ++ t.zctx))) (fun T => call (read T) ret)
```

that is: thread the preparation variables, quote the context (including them), evaluate the
balanced term, then read the resulting plan. `runFuel` executes with a step budget,
`Prog.exec` / `Qif.normalizeExec` run to completion with `defaultFuel = 100000000`, and `Prog.steps`
counts steps (the `machine : 10756 step(s)` of `--emit stats`).

**Progress.** The rule tag, the data constructors and the queue order determine at most one step,
so every configuration is final or has a unique successor (`Qif.State.step_deterministic`,
`Qif.State.step_eq_none_iff`). The boundary and fundamental lemmas (§4.12) give a finite
evaluation tree for the root, and every reachable state lies on its trace
(`Qif.exec_of_runs`). This holds even under an arbitrary higher-order client.

### 4.12 Why the machine terminates and is correct

**Totality: a logical relation.** Raw values are finite trees of syntax, captured environments and
plans. *Good* values and plans are defined by induction on the result type: the empty value and
the qubit are good; a pair is good if its components are; a sequence value if its two plans are;
and a value at $X \multimap Y$ is good if (2) terminates with a good plan at $Y$ for every good
argument at $X$, for all admissible $d, r$. Good plans are finite trees with good return leaves.
Three auxiliary lemmas:

- **Binding.** If $T$ is good and $K$ terminates on good values with good plans and the uniform
  indices of (4), then $\mathsf{bind}(T, K)$ terminates with a good plan (induction on the tree
  of $T$; two invocations suffice at `case`). Applying it twice gives pairing.
- **Splitting.** The proof of (5) carries goodness through every clause.
- **Boundary.** Quotes are good and reading a good plan terminates (simultaneous induction on the
  type, then on plan height).

> **Fundamental lemma.** For every balanced derivation and every assignment of good values to the
> context on disjoint positions, evaluation terminates with a good plan at the result type, whose
> two lists are exactly those of the environment.

The proof is by induction on the derivation. The interesting case is `expose`: by goodness of
$f$, its application returns a good plan at $A \triangleleft F$; splitting yields two good plans;
by the boundary lemma reading the right one terminates; `post` on the left one gives a good plan
with sides $e + b + r$, for *every* $r$, including arguments that themselves own side outputs.
The proof never applies the fundamental lemma to the result of a rewrite, so it does not need
residual terms to shrink. In Lean: `QifProof/Machine/Good.lean`, theorem `Qif.normalize_runs`.

**Soundness: witness tensors.** Every machine datum denotes a tensor. For
$u : V_A(n, e)$ the *witness* is $W_n \to |A| \otimes W_e$ (pairs: tensor of witnesses; sequence:
$L \star R$; arrows: contraction with the argument; plan constructors: identity, input
composition, side composition, an extra through wire, a controlled sum). If a client has a fixed
action $k$ on its related inputs, its lift by (4) has witness $(k \text{ on } A, d) \circ (u \otimes
\mathrm{id}_d)$ up to fixed shuffles; the sequence laws (6)–(10) follow from associativity of
plugging; and the boundary equations say that the quote is related to the identity tensor
$\eta_A$ and that read-back of a plan related to $u$ denotes its oriented tensor $u^\circ$. At the
root the identity witnesses on the context expose exactly its signed ports, and read-back gives
the tensor of the derivation. The equalities preserve relative phases as well as the whole pure
map. In Lean: `QifProof/Machine/Witness.lean`, `Spec.lean`, `Sound*.lean`, with
`Qif.Cmd.rule_wp` and `Qif.Runs.sound`.

### 4.13 Worked trace I: a control that changes under right association

Let $H = Q \multimap Q$. Take five opaque unary gates $F_0, F_1, U, G_0, G_1$ and a wire $c$, and
form the open term in which the first control passes through $U$ before the second choice:

$$
c : Q \vdash t = \mathsf{letSeq}(\mathsf{qif}(c; F_0, F_1);\ h.h,\ q.\mathsf{qif}(Uq; G_0, G_1)) : H \triangleleft (H \triangleleft Q).
$$

Write $C_F = \mathsf{case}(\mathsf{ret}(F_0), \mathsf{ret}(F_1))$, similarly $C_G$, and let $J$ be
the returned-wire plan. Suppressing identity prefixes, empty keeps and positional shuffles:

$$
\begin{aligned}
 \mathsf{eval}(t)&=[C_F\mid \mathsf{pre}(U,[C_G\mid J])],\\
 \mathsf{split}(\mathsf{pre}(U,[C_G\mid J]))&=(\mathsf{pre}(U,C_G),J),\\
 \mathsf{eval}(\mathsf{assocR}(t))&=[[C_F\mid \mathsf{pre}(U,C_G)]\mid J].
\end{aligned}
$$

The first plan for $H$ has indices $(1, 1)$, since $w(H) = 0$: it takes the original control and
delivers it as a side output. So does the second. The left plan for $H \triangleleft H$ also has
indices $(1, 1)$: **it takes the original control and delivers the updated control** $c' = U(c)$
as its side output. The two negative ports of $H \triangleleft H$ are the ordinary gate inputs
$x, y$; reading the result produces, in time order,

$$
\mathsf{case}_c(F_0, F_1)(x), \qquad c' \leftarrow U(c), \qquad \mathsf{case}_{c'}(G_0, G_1)(y).
$$

The last instruction uses the output wire of the middle instruction. A representation that asked
the left plan to own exactly $w(H \triangleleft H) = 0$ wires would hide this transition on $c$;
equation (1) allows one wire in and one out.

The kernel-checked instance (`Qif.Test.SeqProgress.traceI_compiles`, `traceI_sem`) takes
$F_0 = S$, $F_1 = T$, $U = H$, $G_0 = X$, $G_1 = Y$ and compiles `assocR traceI` to

```text
qubits: c = q0, x = q1, y = q2          outputs (x', y', c') on [q1, q2, q0]
1  negctrl(q0) s q1        -- case_c(F₀, F₁)(x)
2  ctrl(q0)    t q1
3              h q0        -- c' ← U(c)
4  negctrl(q0) x q2        -- case_c'(G₀, G₁)(y)
5  ctrl(q0)    y q2
```

`traceI_sem` states that this flat circuit computes the semantics of the source derivation.

### 4.14 Worked trace II: exposure through an unknown client

Let $H = Q \multimap Q$, $D = Q \multimap H$ and $f = \lambda x.\,\mathsf{qif}(Ux; F_0, F_1)$. The
exposure of $f$ has type $D \triangleleft Q$ and is closed. Take

$$
g : D \multimap Q \;\vdash\; \mathsf{await}(\mathsf{letSeq}(\mathsf{expose}(f);\ h.\,g\,h,\ q.\,q)) : Q \otimes Q.
$$

The occurrence of $h$ is an *argument*: there is no source subterm $h\,u$ to contract, and the
code of $g$ is unavailable. A compiler that searches for that syntactic redex cannot handle this
judgement.

Equation (9) returns $[\mathsf{ret}(h_f) \mid J_Q]$ with $h_f : V_D(0, 1)$; its width is
$w(D) = -1$, so **it has no input and one side output**. The formal client
$\mathsf{quote}_{D\multimap Q}$ takes $x, y$ from $D^-$ and $z$ from $Q^+$, with one side for
$D^+$. Applying it to $h_f$ requests $\mathsf{read}_D(\mathsf{ret}(h_f))$ on $x, y$, which reads
through two smaller types:

$$
\begin{aligned}
 \mathsf{apply}(f,\mathsf{quote}_Q)&=\mathsf{pre}(U,[C_F\mid J_Q]),\\
 \mathsf{split}(\mathsf{apply}(f,\mathsf{quote}_Q))&=(\mathsf{pre}(U,C_F),J_Q),\\
 \mathsf{apply}(h_f,\mathsf{quote}_Q)&=\mathsf{post}(\mathsf{pre}(U,C_F),\mathsf{id}_1).
\end{aligned}
$$

Reading the last plan at $H$ runs $U$ on $x$ and guards $F_0, F_1$ on $y$ by the resulting $c$; it
returns a wire $v$ and the side wire $c$. The formal client forwards $v$ to its own side and
returns $z$. The outer read gives, up to the chosen boundary order,

$$
(x, y, z) \longmapsto (z, c, v),
$$

with $c$ the control output and $v$ the controlled target output: both are wires, and the compiler
never selects a control value. With the client instantiated as $g = \lambda h.\,(h\,x)\,y$ on two
ordinary input wires, the same rules give $(v, c)$; the source closure clause now invokes $h_f$
directly.

The kernel-checked instances (`traceII_compiles`/`traceII_sem` and
`traceIIInst_compiles`/`traceIIInst_sem`, with $U = H$, $F_0 = S$, $F_1 = T$):

```text
traceII      qubits: D⁻ = (x, y) = q0, q1 and Q⁺ = z = q2        outputs on [q1, q2, q0]
1              h q0        -- c ← U(x)
2  negctrl(q0) s q1        -- case_c(F₀, F₁)(y) = v
3  ctrl(q0)    t q1

traceIIInst  qubits: x = q0, y = q1                               outputs (v, c) on [q1, q0]
1              h q0
2  negctrl(q0) s q1
3  ctrl(q0)    t q1
```

### 4.15 Worked trace III: a split inside a coherent choice

Let the two arms have type $A \triangleleft B$ with plans $[L_i \mid R_i]$ on $n$ wires with $e$
sides, and associate $\mathsf{qif}(c; t_0, t_1) : (A \triangleleft B) \triangleleft Q$ to the
leftmost result $A$. With the forwarding convention of (10):

$$
\mathsf{assocL}\big(\langle \mathsf{case}([L_0\mid R_0],[L_1\mid R_1]) \mid J_Q\rangle\big)
\;\to\; [\mathsf{case}(L_0, L_1) \mid [\mathsf{case}(R_0, R_1) \mid J_Q]].
$$

The middle widths after the first and second stages are $n - w(A) + 1$ and $e + 1$ (the $+1$ is
the control, which passes through both stages). $R_0$ and $R_1$ need not agree on their code; if
one of them applies an exposed closure, it uses the same application rule internally. Releasing
$c$ before the second stage would lose exactly this dependence.

The kernel-checked instance (`traceIII_compiles`, `traceIII_sem`) compiles
`assocL (qif(c; [S | X], [T | Y]))`:

```text
qubits: c = q0, x = q1, y = q2          outputs on [q1, q2, q0]
1  negctrl(q0) s q1        -- case_c(L₀, L₁)
2  ctrl(q0)    t q1
3  negctrl(q0) x q2        -- case_c(R₀, R₁): the control released only at the end
4  ctrl(q0)    y q2
```

### 4.16 From instruction lists to flat circuits

The read-back produces a forward instruction list (`Qif/Machine/Circ.lean`):

```text
inductive Circ : Nat → Type
  | id                          -- nothing
  | gate g (h : g.arity = k)    -- a named gate on all k wires
  | swap a b                    -- exchange two wires
  | seq c₁ c₂                   -- c₁ then c₂
  | par c₁ c₂                   -- side by side on disjoint wires
  | ctrl c₀ c₁                  -- c₀ when the LAST wire is |0⟩, c₁ when it is |1⟩
```

There is no adjoint or inverse constructor. `Circ.toCircuit` converts it to the typed circuit IR of
`Qif/Circuit/`, and `Qif.Circ.denote_toCircuit` proves that both denote the same matrix for any
`[GateInterp K]`. The compiled list is arranged to the boundary $\Gamma^+ A^- W_p \to A^+ \Gamma^-$
of §1.4.

**Flat lowering** (`Qif/Circuit/Lower.lean`) assigns physical qubits, turns nested `ctrl`s into
positive and negative control lists, and resolves block permutations by relabelling qubits for
free; only permutations that depend on a control become controlled SWAPs (the *fix-up swaps*
that put the result of both arms of a `mux` on the same qubits). `Qif.lower_denote_eq` proves
$\llbracket f\rrbracket = P_{\rm out}\,\llbracket c\rrbracket\,P_{\rm in}^\dagger$, and
`QifProof/Machine/LowerOk.lean` proves that lowering never fails on compiled lists (every wire is
a qubit and every gate is applied to exactly its arity).

**Sizes of the running example** (`--emit stats`, kernel-checked flat sizes):

| Pipeline | Neg. cut ports | Prep. qubits | Environment | Flat circuit |
|---|---|---|---|---|
| `dilate → simplify → compile` | 0 | 0 | 6 α, 6 ζ | 8 qubits, 18 gates (6 swaps), ≤ 2 controls |
| `dilate → compile` (`--no-simplify`) | > 0 | 0 | 6 α, 6 ζ | 8 qubits, 18 gates (6 swaps), ≤ 2 controls |

Both are checked in the kernel by `Qif.Examples.LowerTest.switchSimp_lower` and
`switchRaw_lower` (`lowersWith … 8 18 6 2`), and both give the SWITCH Choi matrix
(`Qif.Examples.SwitchTest.simp_choi`, `raw_choi`).

---

## 5 Unbounded `while` and the SWAP-clock operational semantics

This chapter explains how a program with `while` is executed. It follows
`docs/while-progress.tex` (equation numbers (1)–(10) refer to that note); the implementation is
in `Qif/While/` and the proofs in `QifProof/While/`.

The plan in one paragraph: compile every loop body **once**, by the finite machine of chapter 4,
into a *template* in which the recursive call is an opaque slot. Run the program in **rounds**.
Each round sweeps once over a finite instruction list; a call that has not been unfolded yet is a
*wait*, which parks the amplitude that reaches it in a coherent position register. At the end of
the round only the running bit `p₀` is measured. If the program has not returned, one more layer
of templates is attached at the frontier, and the next round begins with the pending state
exactly as it was. Nothing is ever undone or restarted.

### 5.1 The loop rule and its denotation

The C-mode rule (1) is

$$
\frac{\Gamma\,;\,x:X\vdash_C S:\mathsf{Bool}\otimes X\qquad X\ \text{first-order}}
     {\Gamma\,;\,\varnothing\vdash_C \mathsf{while}(x.S):X\multimap X}.
$$

A call starts with the supplied state; `false` returns the updated state; `true` supplies it to a
fresh copy of $S$. In particular the final test counts as a step. All linear information shared
with a later iteration must be in $X$. The step may use nested loops and higher-order arguments
internally, and the resulting channel may be bound to a linear variable and used in both arms of
an embedded `qif`. Such a binding has **one logical instance**; two instantiations of a closed
definition are two instances.

**Denotation (2).** Use the finite doubled-tensor (CPM) interpretation of C-mode. The two blocks
of the step are CP maps $B, D : X \to X$ for `false` and `true`; their sum is trace
non-increasing. Then

$$
\llbracket \mathsf{while}(x.S)\rrbracket = \mu L.\,(B + L\circ D) = \sum_{r\ge0}B\circ D^{r}.
$$

For every positive $\rho$, the traces of the first $m$ terms plus $\mathrm{Tr}\,D^m(\rho)$ are
bounded by $\mathrm{Tr}\,\rho$ (telescoping); the partial sums increase in the positive order and
have bounded trace, so the limit exists, is CP, solves the equation, and lies below every CP
pre-fixed point. Loss inside a nested step and infinite continuation both contribute to
non-return.

### 5.2 What a round counts: the graded loop equation

Give the C interpretation a formal cost variable $u$, and write
$C_M(u) = \sum_{k\ge0} u^k C_{M,k}$, where $C_{M,k}$ is the part of the program's channel that
returns after exactly $k$ loop-body entries. The rules:

- finite leaves and pure embeddings have degree zero (a coherent `qif` is built first and its
  whole tensor is doubled);
- linear rules act coefficientwise; links and tensor products add degrees (convolution); an
  application of a bound channel in two Q arms links its *one* C producer into one pure consumer;
- a classical case adds the guard degree to the degree of the selected branch;
- a loop, with step series $B(u)$ and $D(u)$, has the graded series $W(u)$ defined by

$$
W(u) = u\,B(u) + u\,W(u)\,D(u),
\qquad W_0 = 0,\qquad W_{k+1} = B_k + \sum_{i+j=k} W_i\,D_j .
\qquad (3)
$$

**Every body entry costs one round**, including the entry that exits and the entries of nested
loops. Some consequences:

| Program | First round with return mass |
|---|---|
| no loop at all | round 0 |
| one loop that exits at once | round 1 |
| two independent loops that both exit at once | round 2 (the costs add, even though each needs only one level of unfolding) |
| an outer loop calling an inner loop | round 2 |

For a body of cost zero ($B(u) = B_0$, $D(u) = D_0$) the series is $W_{r+1} = B_0 \circ D_0^r$:
the run that continues $r$ times returns in round $r + 1$.

At $u = 1$ the graded sum agrees with (2). The rounds of the execution are indexed by this total
cost: the round in which an amplitude returns is exactly the number of body entries on its
history.

In Lean (`QifProof/While/GradedLoop.lean`), superoperators are `SuperOp K xs ys`, graded series
are `Graded α := Nat → α` with `gShift` (multiplication by $u$) and `gComp` (convolution), and

- `whileLoop B D` is the series (3); `whileLoop_fixpoint` proves
  `whileLoop B D = gAdd (gShift B) (gShift (gComp (whileLoop B D) D))`, and `whileLoop_unique`
  that it is the only solution;
- `returnLe B D n = Σ_{k≤n} whileLoop B D k` is the cumulative return; `returnLe_succ` adds one
  coefficient;
- `whileLoop_const` and `returnLe_const` give the constant-step forms
  $W_{r+1} = B_0 \circ D_0^r$ and $\mathrm{Return}_{\le n+1} = \sum_{r\le n} B_0\circ D_0^r$;
- `telescoping_eq` / `telescoping_le` are the trace identities for trace-preserving /
  trace-non-increasing steps.

### 5.3 Templates and slots

Expand acyclic globals by instance. Replace each outermost occurrence of a loop by a distinct
**slot** $i : X_i \multimap X_i$; the resulting finite program is the *root template*. The
one-step template for a slot with body $S$ is

$$
\lambda x.\ \mathsf{let}\ (b,y)=S[x]\ \mathsf{in}\ \mathsf{cif}\ b\ \mathsf{then}\ \mathsf{call}_{\rm next}(y)\ \mathsf{else}\ y .
\qquad (4)
$$

Direct loops inside $S$ get distinct child slots; the `next` slot also names a child and points
back to this template. This is finite code with a recursive table. An **instance address** is the
word of child names from the root; its length is its depth, starting at one.

Each template is dilated (with the slots as opaque first-order constants) and compiled by the
finite machine. The local `α` preparations, `ζ` sinks, zero extensions and branch padding of the
finite translation are fixed; in particular the control of each classical case goes to a private
output sink. In the implementation (`Qif/While/Template.lean`), `Term.renum` finds the loops
and assigns each outermost call a slot `k, k + 1, …`, `stepTerm` builds the one-step term (4)
whose `call` gate is `Gate.call i |X♯|`, and `compileStep` / `compileWhile` compile the root and
each loop template through `Qif.pipeline` (which invokes `Qif.normalizeExec`), `Qif.lower`, and a
`homeFixup` permutation: on local wires `0 … nIn+w+z-1`, the `α` inputs occupy `0 … nIn-1`, the
state occupies `nIn … nIn+w-1` at both ends, and the zero inputs occupy `nIn+w … nIn+w+z-1` (where
the `nIn + z` environment sinks land at the end of the body). Each template is compiled once,
however many times it is unfolded.

### 5.4 Private register sorts and the register lemma

A slot must be compiled before the compiler knows how large the environment of the call behind it
will be (it depends on how deep the unfolding will go). The note solves this by *parametricity*:

- give each direct child $i$ an extra opaque **register sort** $E_i$, one input $e_i : E_i$ and
  one sink $d_i : E_i \multimap I$;
- at the slot use the pure closure
  $\lambda x.\ \mathsf{let}\ (y, e') = V_i(x, e_i)\ \mathsf{in}\ \mathsf{let}\ () = d_i(e')\ \mathsf{in}\ y$,
  where $V_i$ is a gate symbol on $X_i^\sharp \otimes E_i$; a classical alternative missing that
  slot passes $e_i$ straight to $d_i$;
- count widths in the free abelian group generated by the ordinary qubit and the private sorts
  (each sort its own unit vector).

> **Register lemma.** One finite normalisation of the template yields a list valid for every
> replacement of each $E_i$ by a finite qubit block, including an empty block. Its signed tensor
> is the template tensor with the specified gates on the blocks.

The proof is the finite proof of chapter 4 with count vectors instead of integers: the only
width-sensitive step is splitting, whose middle vector $m = n - w(A)$ is witnessed by a returned
pair of plans, and in a choice the two middle vectors coincide sort by sort. Canonically the
private wires sit at the end at each instruction boundary, so a slot acts on its named data
positions and on one external block that nothing else in the parent touches. **Installing a
larger block later cannot change an old gate, its data positions, or its guard.**

### 5.5 Logical calls and call sites: `a` versus `p_j`

Two different identifiers are attached to every call, and confusing them breaks either
correctness or interference.

| Identifier | What it names | Owns | Shared between the arms of a `qif`? |
|---|---|---|---|
| **Logical address** `a` | one source call (one instance of a bound loop, at one depth) | the environment register of that call: its coins, `α`, `ζ` and private block | **yes**: all physical copies of the same logical call act on the same register |
| **Physical site** `j` | one physical copy of a slot instruction in the generated list | the wait bit `p_j` | **no**: every copy has its own bit |

In `while_switch.qif`, `f` is bound once, so the call `f` in the arm `λy. f (Z y)` and the call
`f` in the arm `λy. Z (f y)` are the **same logical call** (they share the coin of round 1, of
round 2, …), but **different sites** (one waits before `Z`, the other after). The table of
`docs/while-progress.ja.md` summarises it: *the logical call owns the environment, the site owns
the wait bit*.

Why both are needed:

- if the coin were allocated per *site*, the two orders would leave different coin records in the
  environment; the records would reveal the order and the interference of §1.7 would vanish
  (exactly like the execution-order bookkeeping of §1.5);
- if the wait bit were allocated per *logical call*, the two orders could not wait at two
  different places in the instruction list at the same time.

In the implementation (`Qif/While/Clock.lean`), `Frontier.addr` (and `Block.addr`) is the
logical address `List Nat`, `extend` calls `frontierAddrs` and `allocate` to allocate **one
environment block per distinct logical address** at a frontier (in lexicographic address order) and
calls `rewrite` to assign **a fresh physical site per wait copy** in instruction order, and the
self-recursive wait `next` (`slot 0`) of (4) is guarded by the template's continue flag `b`.

### 5.6 Growing the list: lazy one-layer unfolding

Flatten each finite template in its given order. A coherent case adds its literal to every
instruction of the corresponding arm, including permutations; write $g$ for the resulting
conjunction of literals (the **guard**). A slot under $g$ becomes the marked instruction
$\mathsf{wait}_j^g$ with a suspended template at logical address $a$.

$L_0$ contains the root, with all its slots suspended. To form $L_{n+1}$, perform the following
rewrite once at each current frontier, in list order:

$$
\underbrace{\mathsf{wait}_j^g\{a\}}_{\text{unexpanded}}
\quad\Longrightarrow\quad
\underbrace{\mathsf{wait}_j^g}_{\text{retained}}\ \cdot\ \mathrm{guard}_g(\mathrm{body}(a)).
\qquad (5)
$$

- The body is the compiled template (4) on the slot's data positions; its children enter as
  suspended waits with **fresh** site identifiers.
- One new local environment block is used per logical address expanded at this level.
- An existing wait **keeps its identifier**, even when newly inserted gates precede it.
- A newly inserted frontier is never expanded in the same pass.
- Every inserted instruction carries $g$ (including the parent guards); none writes its wires.

In $L_n$, bodies are present through depth $n$, and the last waits are at depth $n + 1$.

**The formal meaning of a wait.** For the proofs, a wait is interpreted by the polynomial

$$
D_g(z) = (I - P_g) + z\,P_g ,\qquad (6)
$$

where $P_g$ is the basis projector of the guard (the empty guard has $P_g = I$). Ordinary
instructions are constant; $U_n(z)$ is the product of the list in execution order and $J_n$
appends the prescribed preparations. The indeterminate $z$ counts the delays an amplitude
suffers; there is no phase oracle for $z$ in the execution.

### 5.7 The one-hot position register and the sweep

Keep one bit $p_0$ for *running* and one bit $p_j$ per physical wait site. Exactly one position
bit is high on each basis component: $|0\rangle_{\rm pos}$ (meaning $p_0 = 1$) is "running" and
$|j\rangle_{\rm pos}$ is "waiting at $j$". Superpositions of positions are allowed. The register is
initialised to the running position; a new site receives a bit in state $|0\rangle$.

One **sweep** visits the current list left to right, once, replacing each instruction as follows:

$$
\begin{array}{ccl}
   G^g\text{ on data} &\longmapsto& G\text{ on those data under }p_0=1\text{ and }g,\\[2pt]
   \mathsf{wait}_j^g &\longmapsto& \mathrm{SWAP}(p_0,p_j)\text{ under }g\text{ only}.
\end{array}
\qquad (8)
$$

The same rule for $G$ covers layout permutations. A wait SWAP is implemented by three controlled
bit flips with the extra literals of $g$, and both rules preserve one-hotness.

**Why the wait omits $p_0 = 1$.** This is the heart of the construction. The SWAP must do two
things at once:

1. **capture**: a running amplitude (with $p_0 = 1$) that satisfies $g$ moves into position $j$;
2. **release**: the amplitude that was parked at $j$ in the previous round (with $p_j = 1$, hence
   $p_0 = 0$) moves back into the running position, exactly where it stopped.

A SWAP conditioned on $p_0 = 1$ would perform only the capture, and the parked amplitude could
never resume without some other, history-dependent instruction. Unconditioned on $p_0$, one SWAP
performs both, in one unitary, even when both components are present at once and even when they
carry the same data vector. On the guard the two one-hot sectors $|0\rangle_{\rm pos}$ and
$|j\rangle_{\rm pos}$ are exchanged; off the guard nothing moves.

What happens to an amplitude parked at $j$ during a later sweep: before the sweep reaches $j$,
$p_0$ is low on it, so every data gate (controlled on $p_0 = 1$) and every other site's SWAP
leaves it untouched. At its own SWAP it resumes **immediately after the wait**. It may meet another
wait later in the same sweep, in which case it stops there until the next sweep. The controller
can therefore scan old code without re-applying the old prefix to that amplitude, and no
processed prefix is ever undone.

In Lean (`QifProof/While/Clock.lean`): `PosReg` is the position register, `IsOneHot` /
`InOneHot` the one-hot subspace, `ctrlGate` the gate under $p_0 = 1 \wedge g$, `waitGate j g` the
SWAP under $g$ alone; `ctrlGate_preserves_oneHot` and `waitGate_preserves_oneHot` prove
invariance; `sector_ctrlGate_wait` and `sector_waitGate_other` prove that gates and other sites'
SWAPs fix the amplitude parked at a site; `ctrlGate_unitary`, `waitGate_unitary` prove
unitarity.

### 5.8 The only measurement: `p₀` at the end of every round

At the end of the sweep, $p_0$ is measured in the computational basis.

- **Outcome 1.** The position register is in one fixed state. Return the data, and discard the
  environment and the position register.
- **Outcome 0.** Keep the entire (unnormalised) pending state, add the next layer by (5), and
  start another sweep.

No individual $p_j$, guard or case record is ever measured by the controller. The test is one
complete two-outcome instrument; no division by an outcome probability is needed, and zero-mass
branches may be omitted.

**The transition system.** A configuration carries the ordered list $A$ of unexpanded addresses
with their sites, the current list $L$, the allocated layout, the round $r$ and a subnormalised
state $\rho$ (unchanged fields suppressed):

$$
\begin{aligned}
 (\mathsf{scan}(d::K),\rho)&\to(\mathsf{scan}(K),\mathcal G_{(8),d}(\rho)),\\
 (\mathsf{scan}([\,]),\rho)&\to(\mathsf{test},\rho),\\
 (\mathsf{test},\rho)&\to
   \begin{cases}
      \mathsf{done}(\mathrm{Tr}_{E,\rm pos}\rho_1) & p_0=1,\\
      (\mathsf{extend}(A),\rho_0) & p_0=0,
   \end{cases}\\
 (\mathsf{extend}(j::A),L)&\to(\mathsf{extend}(A),\mathrm{insert}_j(L)),\\
 (\mathsf{extend}([\,]),L')&\to(\mathsf{scan}(L'),L',r+1).
\end{aligned}
$$

Initialisation compiles the root with frontier waits in place of slots, prepares its local wires
and position bits, and starts $\mathsf{scan}(L_0)$ in round 0. Extension freezes the frontier,
allocates new local blocks in lexicographic logical-address order, processes the physical sites
in old list order, appends zeroed position bits for new sites, and tensors fresh inputs onto the
pending state. **A choice of position is never offered to the strategy**: register allocation and
the whole list for a round depend only on the source and the round number; only the binary outcome
decides whether the next list is needed.

In Lean (`QifProof/While/Progress.lean`), the phases are `MachinePhase.scan | measureP0 | extend`,
deterministic steps are `DetStep.instr | endScan | expand`, the measurement is
`MeasureStep.halt | cont`, and `ConfigWF` is the well-formedness invariant.

### 5.9 Why a SWAP extracts one polynomial coefficient

Fix a list $L$ with instructions $1, \dots, m$, all its positions, and an initial vector $v$
(including preparations, possibly entangled with a reference). Let $a_i(r)$ be the data vector in
the *running* mode after the first $i$ instructions of sweep $r$, along the branch that has not
returned in earlier sweeps (unnormalised). At the sweep entrance
$a_0(0) = v$, $a_0(r+1) = 0$, $a_i(-1) = 0$, and ordinary gates satisfy
$a_i(r) = G_i\,a_{i-1}(r)$.

**Wait equation (9).** At a wait at instruction $i$ with unique site $j$ and guard projector $P$:
the old vector in mode $j$ lies in the range of $P$ (initially it is zero); immediately after the
SWAP the new vector at $j$ is $P\,a_{i-1}(r)$, and every other instruction (including the pending
projection) fixes that mode until the same site in the next sweep. Hence

$$
\boxed{\,a_i(r) = (I-P)\,a_{i-1}(r) + P\,a_{i-1}(r-1)\,} \qquad (9)
$$

There is no collision even when the two incoming amplitudes have the same data vector.

**Transfer identity (10).** With $A_i(z) = \sum_{r\ge0} a_i(r) z^r$, (9) says exactly
$A_i(z) = D_g(z)\,A_{i-1}(z)$, and an ordinary gate gives $A_i(z) = G_i A_{i-1}(z)$. Starting from
$A_0(z) = v$,

$$
a_m(r) = [z^r]\,U_L(z)\,v . \qquad (10)
$$

The returned amplitude of sweep $r$ is the $z^r$ coefficient of the list's polynomial. Crucially,
(9) **adds** the two terms on the same running wire before the next instruction; splitting them
into classical histories would give a different machine (and lose the interference).

In Lean: `ClockInstr` (`gate G | wait j hj g`), `applyList`, `DistinctSites`, `roundEntrance`,
`aAfter` and `roundReturned` define the sweep; `ClockInstr.swapClock_recurrence` is (9);
`PolyMat`, `transferPoly`, `aAfter_eq_transferPoly` and `roundReturned_eq_transferPoly` are (10).

### 5.10 Why lazy unfolding is exact

Embed an old state into a larger layout by preparing the fresh private inputs and adding empty
position bits. A site at depth $d$ lies under the inherited guards of its $d - 1$ ancestors;
position names are stable across insertion.

> **Earliest arrival.** In a fixed expansion, the first possible capture at a site of depth $d$
> occurs in sweep $d - 1$ or later; after that site's SWAP, a running amplitude satisfying its
> guard is possible in sweep $d$ or later.

> **Extension lemma.** On $L_{n+1}$ the first $n + 1$ sweeps, numbered $0, \dots, n$, give exactly
> the running *and pending* states of $L_n$ under the embedding.

The new bodies follow waits of depth $n + 1$, none of which can release during those sweeps; each
inserted segment is therefore the identity there, with all its new positions empty; modes waiting
elsewhere pass through untouched; old gates see the same wires by the register lemma; and the
projection on $p_0$ respects the embedding. The lemma compares the **pending vectors themselves**,
with all correlations among sites: agreement of the return probability alone would be too weak to
justify feeding the state to the next circuit.

In Lean (`QifProof/While/Unfold.lean`): `UnfoldTree` (`leaf | seq | waitFrontier | waitExpanded`)
is the unfolding, `flatten` its list, `IsExpansion` the one-layer extension relation,
`WellGuarded`, `MinFrontierDepth` and `SiteAtDepth` the depth bookkeeping; `earliest_arrival` and
`unfolding_preservation` are the two statements above (for $r \le n$, the round entrance, the
end-of-sweep state and the returned amplitude all agree under `embedState`).

### 5.11 Progress and adequacy

**Marked dilation lemma (7).** Write $V_{n,k} = [z^k]\,U_n(z)\,J_n$ and
$\mathrm{Dbl}(V) = V \otimes \overline V$ for the doubling. For every $0 \le k \le n$, with $E$
the full output environment,

$$
\mathrm{Tr}_E\,\mathrm{Dbl}(V_{n,k}) = C_{M,k}, \qquad (7)
$$

and cross terms at distinct degrees vanish after the same trace. (The CP coefficient is formed by
*first* extracting the amplitude coefficient and *then* doubling; squaring the formal variable
would count the same cost twice.)

**Progress.** Every template has finite syntax, because recursive calls are slots; the finite
strategy terminates on it by the finite theorem and the register lemma. A round expands a fixed
finite frontier, a sweep visits a finite list, and the end test is a complete binary instrument.
On non-return the empty-running sector consists of waiting modes, by one-hotness, so the
controller never needs to identify an occupied site or decide whether an amplitude is zero.
**Every reachable non-final configuration has a next action**, including in rounds where the
halting probability is zero.

**Adequacy.** At the start of sweep $r$ the actual pending state is the state obtained by running
the earlier sweeps on the fixed list $L_r$ (induction with the extension lemma). Equation (10) then
gives $V_{r,r}$ for the amplitude returned in sweep $r$, and (7) turns it into $C_{M,r}$. Distinct
return times are classical alternatives, so

$$
\mathrm{Return}_{\le n}(M) = \sum_{k=0}^{n} C_{M,k}, \qquad
\mathrm{Return}_{\infty}(M) = \llbracket M\rrbracket_{\rm CPM},
$$

and for a normalised input $\rho$

$$
\Pr_\rho[\text{still pending after round } n] = 1 - \sum_{r=0}^{n}\mathrm{Tr}\big(C_{M,r}(\rho)\big),
\qquad
\Pr_\rho[\text{never returns}] = 1 - \mathrm{Tr}\big(\llbracket M\rrbracket_{\rm CPM}(\rho)\big).
$$

Progress holds even when the second probability is one; no convergence rate is needed to generate
any given round.

In Lean:

| Statement | Lean | File |
|---|---|---|
| the $p_0$ measurement is complete: $P_{\rm halt}^\dagger P_{\rm halt} + P_{\rm cont}^\dagger P_{\rm cont} = I$ | `measurement_completeness` | `Progress.lean` |
| halted plus continuing trace equals the trace before measuring | `trace_haltReturn_add_contState` | `Progress.lean` |
| deterministic steps are deterministic and preserve well-formedness | `detStep_deterministic`, `detStep_preserves_wf`, `measureStep_preserves_wf` | `Progress.lean` |
| a scan always reaches the measurement | `scan_reaches_measureP0` | `Progress.lean` |
| every reachable non-final configuration has a unique deterministic step or the complete $p_0$ instrument | `while_operational_progress` | `Progress.lean` |
| the same with zero halting mass | `zero_halting_still_progresses` | `Progress.lean` |
| marked dilation: round channel = traced doubled transfer coefficient | `marked_dilation_channel` | `Adequacy.lean` |
| expansion of compiled template trees is an `IsExpansion` | `expandTreeAux_isExpansion` | `Adequacy.lean` |
| graded adequacy for first-order constant-step loop chains | `loopChain_roundChannel_eq_whileLoop`, `returnLe_eq_gradedSum` | `Adequacy.lean` |
| Loewner monotonicity, trace bound and least fixpoint of $\mathrm{Return}_\infty$ | `returnLe_monotone_loewner`, `returnLe_trace_le`, `returnInf_leastFixpoint` | `Adequacy.lean` |

### 5.12 Round by round: the SWITCH of a loop

Take `while_switch.qif` (§1.1): `F` tosses a fresh fair coin each step, exits unchanged on `0`,
applies `X` and repeats on `1`; `G = Z`. The control is prepared in $|+\rangle$. Order 0 runs `F`
then `Z`, order 1 runs `Z` then `F`, with **one logical instance** of `F`. Write $P_b$ for the
order projector and $x$ for the target.

**Sweep 0.** Before any loop body is installed, the list is

$$
\mathsf{wait}_a^{\,q=0},\quad Z^{\,q=0},\quad Z^{\,q=1},\quad \mathsf{wait}_b^{\,q=1}.
$$

1. $\mathsf{wait}_a^{q=0}$ swaps $p_0$ and $p_a$ on the order-0 component: it parks at $a$.
2. $Z^{q=0}$ acts on nothing (the order-0 component is no longer running).
3. $Z^{q=1}$ acts on the running order-1 component: $x \mapsto Zx$.
4. $\mathsf{wait}_b^{q=1}$ parks the order-1 component at $b$.

The pending vector (position, order, target) is

$$
2^{-1/2}\big(|a\rangle|0\rangle x + |b\rangle|1\rangle Zx\big).
$$

No running component remains, so the test returns "pending" with certainty, and **the relative
phase between the two orders is intact**.

**Extension.** Insert the guarded copies of the first body of `F` after $a$ (guard $q=0$) and after
$b$ (guard $q=1$). They are two sites but **one logical call**: both use the same first coin.

**Sweep 1.** The running amplitude at the start is zero.

1. $\mathsf{wait}_a^{q=0}$ releases the order-0 amplitude, which runs the body: coin $0$ exits
   with $x$; coin $1$ applies $X$ and parks at the new site $a_1$.
2. $Z^{q=0}$ acts on the running order-0 component: the exiting part becomes $Zx$.
3. $Z^{q=1}$ is skipped by the order-1 amplitude, which is still parked at $b$: this is what
   "resume where it waited" means.
4. $\mathsf{wait}_b^{q=1}$ releases the order-1 amplitude (already $Zx$), which runs the body with
   the **same coin**: coin $0$ exits with $Zx$; coin $1$ applies $X$ and parks at $b_1$.

The two exit components now have the same position, the same coin record and the same target
$Zx$, so they add coherently: the returned order is $|+\rangle$ with total mass $1/2$ in this
sweep. The continuing components are held at $a_1$ and $b_1$.

**Later sweeps.** After $r$ continuations, the map returned at cost $r + 1$ has the Kraus
representative

$$
K_r = 2^{-(r+1)/2}\big(P_0\otimes ZX^r + P_1\otimes X^r Z\big),
$$

so the order is $|+\rangle$ for even $r$ and $|-\rangle$ for odd $r$, and

$$
\Pr(+) = \sum_{j\ge0} 2^{-(2j+1)} = \tfrac23 .
$$

Running `lake exe qifc examples/while_switch.qif --rounds 7 --emit sim --input "+0"` prints this
exact halting table and cumulative control marginals (notice `ret.1` is the control `c` and `ret.0`
is the target `x`):

```text
Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)    P(returned by r)    pending after r
  0      0 ≈ 0.000000      0 ≈ 0.000000        1 ≈ 1.000000
  1      1/2 ≈ 0.500000    1/2 ≈ 0.500000      1/2 ≈ 0.500000
  2      1/4 ≈ 0.250000    3/4 ≈ 0.750000      1/4 ≈ 0.250000
  3      1/8 ≈ 0.125000    7/8 ≈ 0.875000      1/8 ≈ 0.125000
  4      1/16 ≈ 0.062500   15/16 ≈ 0.937500    1/16 ≈ 0.062500
  5      1/32 ≈ 0.031250   31/32 ≈ 0.968750    1/32 ≈ 0.031250
  6      1/64 ≈ 0.015625   63/64 ≈ 0.984375    1/64 ≈ 0.015625
  7      1/128 ≈ 0.007813  127/128 ≈ 0.992188  1/128 ≈ 0.007813

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret.0    ret.1
  0      0        0
  1      1/4      1/2
  2      3/8      1/2
  3      7/16     5/8
  4      15/32    5/8
  5      31/64    21/32
  6      63/128   21/32
  7      127/256  85/128

Conditional on returning by round 7 (divide by 127/128):
  ret.0 (q[1], the same physical qubit as input x): P(0 | returned) = 85/127 ≈ 0.669291    P(+ | returned) = 1/2 ≈ 0.500000
  ret.1 (q[0], the same physical qubit as input c): P(0 | returned) = 1/2 ≈ 0.500000    P(+ | returned) = 85/127 ≈ 0.669291
```

Odd rounds put their whole return mass into `ret.1 = +`, even rounds none. Conditioning on having
halted by round $R$: at every even $R = 2m$ (such as `--rounds 8`) the halted mass is $1 - 4^{-m}$
and the halted-and-`+` mass is $\tfrac23(1 - 4^{-m})$, so `P(+ | returned) = 2/3` exactly; at
$R = 7$ it is `85/127`.

### 5.13 More benchmarks: two loops, nesting and divergence

**Two loops** (`while_two.qif`). Replace `Z` by a second independent fair loop `G` that applies
`Z` on continuation. For $a$ and $b$ continuations the total cost is $k = a + b + 2$, and the two
orders have relative sign $(-1)^{ab}$. For $k \ge 2$ the return mass of round $k$ is
$(k-1)2^{-k}$, and the joint mass of returning and `+` is $2^{-k}$ times the number of pairs with
$ab$ even. In the limit $P(+) = 1 - (1/3)^2 = 8/9$. One order can start its second loop while the
other is still in its first; the machine never measures this difference.

Running `lake exe qifc examples/while_two.qif --rounds 5 --emit sim --input "+0"` prints:

```text
Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)   P(returned by r)  pending after r
  0      0 ≈ 0.000000     0 ≈ 0.000000      1 ≈ 1.000000
  1      0 ≈ 0.000000     0 ≈ 0.000000      1 ≈ 1.000000
  2      1/4 ≈ 0.250000   1/4 ≈ 0.250000    3/4 ≈ 0.750000
  3      1/4 ≈ 0.250000   1/2 ≈ 0.500000    1/2 ≈ 0.500000
  4      3/16 ≈ 0.187500  11/16 ≈ 0.687500  5/16 ≈ 0.312500
  5      1/8 ≈ 0.125000   13/16 ≈ 0.812500  3/16 ≈ 0.187500

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret.0  ret.1
  0      0      0
  1      0      0
  2      1/8    1/4
  3      1/4    1/2
  4      11/32  5/8
  5      13/32  3/4
```

Round 2 is the first with return mass (two loops, two ticks). In round 4, of the three pairs
$(a, b)$ with $a + b = 2$, only $(1, 1)$ has $ab$ odd, so `ret.1 = +` increases by
$2 \cdot 2^{-4} = 1/8$ (from `1/2` to `5/8`) while the total halted mass increases by $3/16$.

**Nested loops** (`while_nested.qif`). An outer step runs the inner loop `inner`, then uses a
fresh fair coin to exit or repeat. Counting only return mass, the inner generating function is
$f(u) = u/(2-u)$ and

$$
w(u) = \tfrac{u}{2}\,f(u)\,(1 + w(u)) = \frac{u^2}{4 - 2u - u^2},
$$

with first coefficients $0, 0, \tfrac14, \tfrac18, \tfrac18$: the outer call and every inner call
each consume their own tick. Running `lake exe qifc examples/while_nested.qif --rounds 4 --emit sim --input "0"`
gives halting masses `0, 0, 1/4, 1/8, 1/8`, cumulative `1/2`, returned state `diag(3/8, 1/8)`, and
conditional output `P(0 | returned) = 3/4` (§6.11).

**Partial divergence** (`mixed` in `CheckWhileClock.lean` / `python/check_while_clock.py`). A classical fair bit returns immediately on `0` (visible in round
0) and enters a loop that continues forever on `1`. Round 0 halts with mass `1/2`; every later
round halts with mass `0`, and the pending mass stays `1/2` forever. The machine still makes
progress in every round (`zero_halting_still_progresses`).

**Summary, through round 8** (kernel-checked, and reproduced by `python/check_while_clock.py`):

| Benchmark | Returned | Pending | Returned and `+` | Limit of `+` | Lean |
|---|---|---|---|---|---|
| SWITCH of `F` and `Z` | 255/256 | 1/256 | 85/128 | 2/3 | `switch_totals_8` |
| SWITCH of two loops | 247/256 | 9/256 | 55/64 | 8/9 | `two_totals_8` |
| Nested loop | 201/256 | 55/256 | — | — | `nested_totals_8` |
| Partial divergence | 1/2 | 1/2 | — | — | `mixed_totals_8` |

Each benchmark also passes `runCheck` (`switch_check_8`, `two_check_8`, `nested_check_8`,
`mixed_check_8`), which verifies in every round: unfolding preservation, norm preservation,
equality of the returned amplitude with the polynomial coefficient, conservation of total
probability, and the closed-form per-round masses.

### 5.14 Measuring the wait site destroys the interference

Suppose a controller measured *where* the SWITCH is waiting after round 0, i.e. projected the
pending state onto "parked at $a$" (order 0, `F` first) or "parked at $b$" (order 1). That
measurement reveals the order. Afterwards each branch runs on its own, the two exit components of
every later round no longer add coherently, and the `+` probability of the control is $\tfrac12$
of the halted mass. The kernel computes (`switchMeasuredWaitPlus`):

| Through round | 1 | 3 | 5 | 8 |
|---|---|---|---|---|
| Unmeasured: returned and `+` | 1/2 | 5/8 | 21/32 | 85/128 |
| Wait site measured after round 0 | 1/4 | 7/16 | 31/64 | 255/512 |

and `switch_measured_wait_lt_unmeasured` proves $255/512 < 85/128$. In `qifc`, adding
`--measure-sites` enables the same destructive experiment on any `while` program. For
`lake exe qifc examples/while_switch.qif --rounds 8 --measure-sites --emit sim --input "+0"`, the
output header notes:

```text
destructive experiment: the whole position register is measured after round 0 (which wait site), which removes the interference between the sites
```

the off-diagonal `+` terms vanish from the returned density matrix, and the cumulative `ret.1 = +`
marginal drops from `85/128 ≈ 0.664063` (`P(+ | returned) = 2/3`) to `255/512 ≈ 0.498047`
(`P(+ | returned) = 1/2`), matching `lake exe smoke` (`measured-sites P(+ ≤ 8) = 255/512`).

Allocating the coin by physical copy instead of by logical instance has the same effect: it leaves
a record of the order in the environment.

### 5.15 The implementation contract

What any implementation of this scheme must retain (from the last page of the note):

- **At the source boundary.** The C-only rule (1) with a first-order state; the program linked at a
  data boundary. The quantum part may contain arbitrary finite higher-order cuts, including
  `assocR` and `expose`. There are neither unguarded recursive definitions nor a pure quantum
  `while`, and a repeated body cannot capture a free linear variable.
- **At the compilation boundary.** Compile one layer with slot symbols using the finite machine
  with side outputs. Preserve the identity of a logical environment across placements; preserve
  the identity of every existing wait across growth; inherit every enclosing guard on every new
  instruction, including permutations and waits. Templates may be cached; an optimiser would have
  to preserve the delay semantics and the embedding of pending states.
- **At the execution boundary.** One running bit and one waiting bit per physical site. Each sweep
  executes a finite controlled list and measures the running bit. Old gates can reappear in later
  lists; an amplitude resumes where it waited; no processed prefix is undone. The controlled form
  of each named gate (with its phase) must be available. There is no single-query guarantee and no
  bound on expected running time.

The three independent proof obligations are the register lemma (§5.4), the identification of
degrees with source costs (§5.11), and the extension of actual pending states (§5.10). The last
one is what permits lazy execution on a single input.

---

## 6 OpenQASM 3.0 synthesis, visualizer and exact simulator

### 6.1 The `qifc` command line

```text
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N]
     [--rounds R] [--measure-sites] [--out FILE] (FILE.qif | --example switch)
```

Run it through Lake as `lake exe qifc ARGS…`; `lake exe qifc --help` prints the synopsis.
Options may appear in any order.

| Option | Default | Meaning |
|---|---|---|
| `FILE.qif` | | the source file (exactly one input) |
| `--example switch` | | use the built-in copy of `examples/switch.qif` instead of a file |
| `--dialect new\|qcqc\|lics` | the file's `#dialect`, else `new` | surface dialect; overrides the directive (§3.10) |
| `--no-simplify` | simplify on | skip pass 3 (the β/mux simplification) |
| `--budget N` | `4096` | size budget of the simplifier |
| `--emit ir` | | the elaborated program, the Q-mode body after dilation (and simplification), its negative cut ports, and the size of the compiled instruction list (§6.7) |
| `--emit flat` | | the flat qubit circuit as an assembly-like listing with the role of every qubit (§6.5) |
| `--emit qasm3` | **default** | OpenQASM 3.0 with `ctrl @` / `negctrl @` modifiers, documented wire roles and `prog` aliases (§6.3) |
| `--emit qasm2` | | OpenQASM 2.0 over `qelib1.inc`, with exact decompositions (§6.4) |
| `--emit viz` | | a Unicode text diagram (§6.8) |
| `--emit svg` | | a standalone SVG drawing (§6.8) |
| `--emit stats` | | size statistics (§6.6) |
| `--emit sim` | | exact simulation: the Choi matrix (§6.9); with `--input`, the output state on one input (§6.10) |
| `--input SPEC` | | with `--emit sim`: the program input state |
| `--width N` | `100` | with `--emit viz`: maximum line width; longer circuits are wrapped into panels |
| `--rounds R` | | for programs containing `while`: emit and simulate rounds `0 … R` (§6.11) |
| `--measure-sites` | off | with `--rounds` and `--emit sim`: measure the wait sites after round 0, the decoherence experiment of §5.14 |
| `--out FILE` | standard output | write the output to `FILE` (the command then reports `wrote FILE`) |
| `--help` | | print the synopsis |

**Exit status.** `0` on success; `1` on a compile error (`error: LINE:COL: Kind: message`), an
unreadable file, or a lowering error (`error: lowering failed: …`); `2` on a command-line error,
in which case `(run qifc --help for the usage)` is printed after the message. Command-line errors
include an unknown option or dialect, a malformed number, an option without its argument, two
inputs, `--input` without `--emit sim` and `--width` without `--emit viz`.

### 6.2 Wire layout and roles

Every wire of a compiled finite program has one of four roles:

| Role | Tag | Meaning |
|---|---|---|
| program | `prog` | parameters of `main` on the input side (named after the source when known: `c`, `x` for the SWITCH; otherwise `arg`, `arg.0`, …), the result on the output side (`ret`, `ret.0`, …), and context variables `x0, x1, …` for open terms |
| environment input | `alpha` | prepared in $\lvert1\rangle$ (`reset; x`) |
| environment sink | `zeta` | discarded at the end (traced out); **never measured or checked** |
| preparation qubit | `zero` | `z0, z1, …`, prepared in $\lvert0\rangle$ (`reset`) and **consumed** by the circuit: the zero inputs of register injections and constant kets |

The wire **order** follows the compiled artifact:

- inputs: $\Gamma^{\sharp+}$, then $\alpha_1 \dots \alpha_{n_{\rm In}}$, then $A^{\sharp-}$, then the
  preparation qubits $z_0 \dots z_{p-1}$;
- outputs: $\Gamma^{\sharp-}$, then $\zeta_1 \dots \zeta_{n_{\rm Out}}$, then $A^{\sharp+}$.

There is no work register and no closure ancilla, so nothing has to be "returned clean".
`main` is closed ($\Gamma = [\,]$), so for a program of type $A \multimap B$ the inputs are
`α | arg | z` and the outputs are `ζ | ret`. Physical qubits are numbered in input order; the
output layout says which physical qubit carries each output wire after the circuit (the lowering
relabels qubits for free). A multi-qubit wire is big-endian.

For the SWITCH: `q[0]`–`q[5]` are α₀…α₅, `q[6]` is the parameter `c` (the control) and `q[7]`
is the parameter `x` (the target); at the end the result `ret.0` (target) is on `q[2]`, `ret.1`
(control) on `q[6]`, the same physical qubit as the input `c`, and the six sinks are on
`q[0], q[1], q[5], q[3], q[4], q[7]`. The parameter names are recovered from the source by
`Qif/ParamNames.lean` and used by every printer.

A program with `while` adds a **position register** `p` (§6.11): `p[0]`, the running bit,
prepared in $\lvert1\rangle$ and measured at the end of every round, and `p[1] … p[J]`, one wait
bit per call site, prepared in $\lvert0\rangle$ and never measured.

### 6.3 Reading the OpenQASM 3 output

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
//   q[0]  alpha0  alpha: environment input, prepared in |1>
//   q[1]  alpha1  alpha: environment input, prepared in |1>
//   q[2]  alpha2  alpha: environment input, prepared in |1>
//   q[3]  alpha3  alpha: environment input, prepared in |1>
//   q[4]  alpha4  alpha: environment input, prepared in |1>
//   q[5]  alpha5  alpha: environment input, prepared in |1>
//   q[6]  c       prog input
//   q[7]  x       prog input
// Output layout:
//   q[0]  zeta0  zeta: environment sink, discarded (traced out), never measured
//   q[1]  zeta1  zeta: environment sink, discarded (traced out), never measured
//   q[5]  zeta2  zeta: environment sink, discarded (traced out), never measured
//   q[3]  zeta3  zeta: environment sink, discarded (traced out), never measured
//   q[4]  zeta4  zeta: environment sink, discarded (traced out), never measured
//   q[7]  zeta5  zeta: environment sink, discarded (traced out), never measured
//   q[2]  ret.0  prog output
//   q[6]  ret.1  prog output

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
negctrl @ negctrl @ swap q[6], q[7], q[1], q[2];
negctrl @ h q[6], q[2];
negctrl @ cx q[6], q[2], q[3];
negctrl @ negctrl @ x q[6], q[2], q[4];
negctrl @ negctrl @ swap q[6], q[2], q[4], q[5];
negctrl @ swap q[6], q[5], q[2];
negctrl @ swap q[6], q[7], q[5];
ctrl @ cx q[6], q[7], q[3];
ctrl @ negctrl @ x q[6], q[7], q[4];
ctrl @ negctrl @ swap q[6], q[7], q[4], q[5];
ctrl @ h q[6], q[5];
ctrl @ cx q[6], q[5], q[0];
ctrl @ negctrl @ x q[6], q[5], q[1];
ctrl @ negctrl @ swap q[6], q[5], q[1], q[2];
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
  gate's own operands.
- **The two arms.** Gates 1–10 are controlled negatively on the control qubit `q[6]`: they are
  arm 0 of the outer `mux`, the `else` branch `λy. f (g y)`. Gates 11–18 are controlled
  positively on `q[6]`: arm 1, the `then` branch `λy. g (f y)`.
- **The dephasers.** `Dz` compiles to three gates: a `cx` copying the measured bit into its first
  α (the copy leaves as a ζ), and the classical `if` as a controlled `x` and a controlled `swap`
  on its other two α's, which select the re-prepared state. `Dx` is the same between two `h`
  gates. In arm 0, `g = Dx` runs first (gates 1–5, environment `q[0]`–`q[2]`) and `f = Dz` second
  (gates 6–8, environment `q[3]`–`q[5]`). In arm 1, `f = Dz` runs first (gates 11–13, again on
  `q[3]`–`q[5]`) and `g = Dx` second (gates 14–18, again on `q[0]`–`q[2]`). **Each channel
  instance uses the same environment qubits in both arms**: this is the sharing of §1.5, visible
  in the gate list.
- **Fix-up swaps.** Gates 9 and 10 move arm 0's result into the qubit layout in which arm 1
  ends, so that both arms leave the result on the same qubits.
- **No adjoint.** Every gate is `h`, `cx`, `x` or `swap`, i.e. a gate of the source (`H`, the
  `CX` of a dilated measurement, the `X` of `X |1⟩`) or a controlled wire permutation; nothing is
  ever inverted (`Qif.pipeline_gates`).
- **Using the circuit.** Prepare the program inputs on `q[6]` (`prog_in_c`, control) and `q[7]`
  (`prog_in_x`, target), run the gates, read the outputs from `q[2]` (`prog_out_ret_0`, target)
  and `q[6]` (`prog_out_ret_1`, control), and ignore (trace out) the ζ qubits. Never measure or
  post-select the ζ qubits: they hold the environment of the measurements, and conditioning on
  them would change the channel.

**Preparation qubits.** A program with constant kets in Q-mode or an `inj` uses `zero` wires.
`lake exe qifc examples/bell.qif` prints (header abridged):

```text
// 2 qubits, 2 gates (0 swaps), at most 0 control(s) per gate.
//
// Wire roles (all qubits live in the register q; a multi-qubit wire is big-endian):
//   prog   program wires: prepare the input state on the prog inputs and read the
//          result from the prog outputs (aliases prog_in_* / prog_out_* below).
//   zero   preparation qubits: initialized to |0> (reset) and consumed by the circuit
//          (zero inputs of register injections; no work register, no closure ancilla).
//
// Input layout:
//   q[0]  z0  zero: preparation qubit, initialized to |0> (consumed by the circuit)
//   q[1]  z1  zero: preparation qubit, initialized to |0> (consumed by the circuit)
// Output layout:
//   q[0]  ret.0  prog output
//   q[1]  ret.1  prog output

qubit[2] q;

// Named views of the program wires (aliases of q; the gates below address q).
let prog_out_ret_0 = q[0];
let prog_out_ret_1 = q[1];

// zero: preparation qubits, initialized to |0> (consumed by the circuit).
reset q[0];
reset q[1];

// Gates (2), in execution order:
h q[0];
cx q[0], q[1];
```

The two kets `|0⟩` became the preparation qubits `z0`, `z1`, which the circuit consumes: they are
the program outputs.

**A single measuring channel.** `examples/dephase.qif` (`λu. if meas u then |1⟩ else |0⟩`)
compiles to three gates on four qubits (`u` on `q[3]`, three α's on `q[0]`–`q[2]`, result on
`q[2]`):

```text
cx q[3], q[0];
negctrl @ x q[3], q[1];
negctrl @ swap q[3], q[1], q[2];
```

The `cx` is the dilated measurement (the copy in `q[0]` is a ζ); the classical `if` selects, under
the measured bit, which α becomes the result.

### 6.4 OpenQASM 2 output

`--emit qasm2` targets OpenQASM 2.0 with `include "qelib1.inc";`. Every flat gate is decomposed
**exactly** (no approximation, no global-phase drift) into `cx cy cz ch ccx cu1 ry`, with `x`
conjugation for negative controls. A triply controlled X uses one clean ancilla `anc[0]`, declared
only when needed and returned to $|0\rangle$ (this is a property of the decomposition, not of the
compiled program, which has no work register).

| Extra controls on the flat gate | Supported gates |
|---|---|
| none | every gate |
| 1 | `x y z h s sdg t tdg cx cz swap ccx` |
| 2 | `x y z h s sdg t tdg cx cz swap` |
| 3 | `x z` |

Any other combination—and any program with `while`, which needs mid-circuit measurement and adaptive branching (`if (halted == 0)`)—is reported as an error that suggests `--emit qasm3`. The header lines are
ASCII-only (only the source line is printed). A doubly controlled swap such as
`negctrl @ negctrl @ swap q[6], q[7], q[1], q[2]` becomes `cx q[2], q[1]`, a triply controlled X
through `anc[0]`, and `cx q[2], q[1]`, wrapped in `x` conjugations of the negative controls.

### 6.5 The flat circuit listing

`--emit flat` prints the verified `FlatCircuit` directly. For the SWITCH (representative; the
gates are those of §6.3):

```text
; source: examples/switch.qif
; program type: (Q ⊗ Q) ⊸ Q ⊗ Q
; pipeline: dilate → simplify → compile → lower
flat circuit: 8 qubits, 18 gates (6 swaps), at most 2 control(s) per gate
inputs  [0, 1, 2, 3, 4, 5, 6, 7]
outputs [0, 1, 5, 3, 4, 7, 2, 6]
; input qubits (wire order; a multi-qubit wire is big-endian):
;   q0  alpha0  alpha, prepared |1>
;   …
;   q6  c       prog input
;   q7  x       prog input
; output qubits:
;   q0  zeta0  zeta, traced out (never measured)
;   …
;   q2  ret.0  prog output
;   q6  ret.1  prog output
; gates, in execution order (ctrl = control on |1>, negctrl = control on |0>):
 1  negctrl(q6) h q7
 2  negctrl(q6) cx q7 q0
 3  negctrl(q6) negctrl(q7) x q1
 4  negctrl(q6) negctrl(q7) swap q1 q2
 5  negctrl(q6) h q2
 6  negctrl(q6) cx q2 q3
 7  negctrl(q6) negctrl(q2) x q4
 8  negctrl(q6) negctrl(q2) swap q4 q5
 9  negctrl(q6) swap q5 q2
10  negctrl(q6) swap q7 q5
11  ctrl(q6) cx q7 q3
12  ctrl(q6) negctrl(q7) x q4
13  ctrl(q6) negctrl(q7) swap q4 q5
14  ctrl(q6) h q5
15  ctrl(q6) cx q5 q0
16  ctrl(q6) negctrl(q5) x q1
17  ctrl(q6) negctrl(q5) swap q1 q2
18  ctrl(q6) h q2
```

- Lines starting with `;` are comments: the source, the type, the pipeline, and the role of every
  input and output qubit.
- `inputs [i₀, i₁, …]`: the physical qubit of each input qubit, in input-wire order.
- `outputs [o₀, o₁, …]`: the physical qubit of each output qubit, in output-wire order
  (`ζ₀…ζ₅`, `ret.0`, `ret.1` here).
- Each gate line is a gate number, `ctrl(qa)`/`negctrl(qb)` prefixes, the gate name, and its
  target qubits.

This listing is the object of `Qif.lower_denote_eq`: its matrix is the structured circuit's
matrix conjugated by the placement permutations.

### 6.6 Statistics

`--emit stats` fields (finite programs):

| Field | Meaning |
|---|---|
| `type` | the type of `main` |
| `parameters` | the source names of `main`'s parameters (`c, x` for the SWITCH) |
| `pipeline` | `dilate → simplify → compile` or `dilate → compile` |
| `neg. cuts` | negative ports of cut formulas in the compiled Q-mode body (handled by side outputs, no ancilla) |
| `machine` | number of steps of the stack machine (`Prog.steps`) |
| `IR nodes` | size of the compiled instruction tree |
| `IR records` | gates plus block permutations in the compiled circuit |
| `preparation` | number of preparation qubits (`zero` wires) |
| `environment` | the numbers of α inputs and ζ sinks |
| `flat` | qubits, gates, swaps and the maximum number of controls of the flat circuit, or `not lowerable (…)` |
| `controls` | histogram `(number of controls, gate count)` |

The SWITCH values are listed in §2.4. Comparing `--emit stats` with and without `--no-simplify`
shows the effect of the simplifier on the machine run (negative cut ports, steps, records); the
flat circuit is the same 8-qubit, 18-gate circuit in both cases.

### 6.7 The IR listing

`--emit ir` prints the elaborated program (`-- elaborated program`), the Q-mode body after
dilation (and simplification) with its number of negative cut ports, and the size of the compiled
instruction list:

```text
-- elaborated program
def Dz : Q ⊸ Q :=
  (λ(x0 : Q). (if (meas x0) then |1⟩ else (embed { X } |1⟩)))
def Dx : Q ⊸ Q :=
  (λ(x0 : Q). ((λ(x1 : Q ⊸ Q). (embed { H } (x1 (embed { H } x0)))) Dz))
def main : (Q ⊗ Q) ⊸ Q ⊗ Q :=
  (λ(x0 : Q ⊗ Q). (let (x1 ⊗ x2) = x0 in ((λ(x3 : Q ⊸ Q). ((λ(x4 : Q ⊸ Q). embed { ((let x5 ◁ x6 = mux(x1, (λ(x5 : Q). (x3 (x4 x5))), (λ(x5 : Q). (x4 (x3 x5)))) in ((x5 x2) ◁ x6)) |> await) }) Dx)) Dz)))
-- Q-mode body (dilate → simplify), 0 negative cut port(s)
(λ(x0 : Q ⊗ Q). … long first-order body …)
-- compiled instruction list: 10395 node(s), 777 record(s), 0 preparation qubit(s)
```

(The Q-mode body is a single long line; it is abbreviated here.) Binders are printed
`x0, x1, …`; a quantum conditional prints as `mux(c, arm₀, arm₁)` in the internal arm order
(arm 0 = control $|0\rangle$); the `let`s became β-redexes `(λx3. …) Dz`; and gates used in
C-mode are wrapped in `embed { … }`.

### 6.8 The circuit visualiser

`--emit viz` draws the flat circuit as a Unicode text diagram (`Qif/Viz.lean`): one row per
physical qubit, one column per gate, time flowing left to right. Each row is labelled on the left
with its qubit number and its role at the **input** (`α0 |1⟩`, `prog c`, `z0 |0⟩`, …) and on the
right with its role at the **output** (`ζ0 (traced)`, `prog ret.0`, …); because the lowering
relabels qubits for free, the two labels of a row can differ.

| Symbol | Meaning |
|---|---|
| `●` | control active on $\lvert1\rangle$ (positive control) |
| `○` | control active on $\lvert0\rangle$ (negative control) |
| `⊕` | X target of a controlled gate (an uncontrolled X is drawn `[X]`) |
| `[H]` `[Y]` `[Z]` `[S]` `[S†]` `[T]` `[T†]` | a boxed single-qubit gate (`[S†]`, `[T†]` are the source gates `Sdg`, `Tdg`) |
| `×` `×` | the two ends of a SWAP |
| `│` | joins the qubits of one gate |
| `┼` | that vertical line crossing a wire the gate does not touch |
| `»` `«` | a panel break (see `--width`) |

For `examples/choose_gate.qif` (one negatively controlled `H` and one positively controlled `X`
on the target; representative):

```text
Qif circuit diagram: 2 qubits, 2 gates (0 swaps), at most 1 control(s) per gate
source: examples/choose_gate.qif
program type: (Q ⊗ Q) ⊸ Q ⊗ Q
pipeline: dilate → simplify → compile → lower

gates 1–2 of 2
q0  prog c ───○───●── prog ret.1
              │   │
q1  prog x ──[H]──⊕── prog ret.0
```

followed by a legend of the symbols and roles. For the SWITCH, the control `c` on `q6` carries `○`
for the ten gates of arm 0 and `●` for the eight gates of arm 1, and the result leaves on `q2`
(`prog ret.0`) and `q6` (`prog ret.1`).

**Panels.** `--width N` (default 100 characters) bounds the line width. Gate columns are packed
into panels; a wire that continues into the next panel ends with `»` and resumes with `«`. With
`--width 60` the SWITCH is split after gate 10, exactly at the boundary between the two arms.

> **Terminal caveat.** The diagram assumes every character occupies one column. A terminal that
> renders East Asian *ambiguous-width* characters (such as `●`, `○`, `⊕`, `α`, `ζ`) as double
> width will misalign the columns; switch it to single-width ambiguous characters, or use SVG.

**SVG.** `--emit svg` produces the same drawing as a standalone SVG document: grey wires, role
labels coloured by role (program, α, ζ, preparation), filled and hollow control dots, `⊕` targets,
boxed gates, SWAP crosses, gate numbers above the columns, and a legend. Write it to a file and
open it in a browser:

```sh
lake exe qifc examples/switch.qif --emit svg --out switch.svg
```

### 6.9 The exact simulator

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
`1/2 + 1/4ω + -1/4ω³` is $\tfrac12 + \tfrac{\sqrt2}{4} \approx 0.854$. The `--input` reports use
the more readable basis $r + p\sqrt2 + i(c + s\sqrt2)$ of the same field.

#### `--emit sim`: the Choi matrix

`--emit sim` runs the sparse simulator (`Qif/Sim.lean`, proved equal to the matrix semantics by
`Qif.Sim.run_spec` and `Qif.Sim.apply_eq_denote`) on every system basis input, with α prepared in
$|1\dots1\rangle$ and the preparation qubits in $|0\rangle$, traces out the sinks, and prints:

1. `preparation qubits (|0⟩, consumed): p`;
2. the **Choi matrix** of the channel, of size $d_{\rm In} d_{\rm Out}$, with entries
   $J[(i,o),(j,o')] = \Phi(|i\rangle\langle j|)[o,o']$ at row $i \cdot d_{\rm Out} + o$ and column
   $j \cdot d_{\rm Out} + o'$ (unnormalised: its trace is $d_{\rm In}$ for a trace-preserving
   channel);
3. for programs of type `(Q ⊗ Q) ⊸ Q ⊗ Q` only: the probability that the control (the first input
   qubit, which is the second output qubit) is found in $|+\rangle$ when the input is
   $|+\rangle|0\rangle$.

Input and output basis indices are big-endian over the program wires: for the SWITCH,
$i = 2c + x$ and $o = 2t + c$ (outputs are target, control).

```text
preparation qubits (|0⟩, consumed): 0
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

Reading the matrix: each basis input is fully dephased (the target ends up uniformly mixed, the
control unchanged); the off-diagonal entries at, for example, row 0 / column 9 ($i = 0, o = 0$
against $j = 2, o' = 1$) are the surviving coherence between the two control branches. That
coherence is what gives $P(+) = 3/4$ instead of $1/2$. The same matrix is checked in the kernel
against the Choi matrix built from the Kraus operators $K_{ij}$
(`Qif.Examples.SwitchTest.simp_choi`). For `choose_gate.qif` the last line is
`P(+) of the control (first input qubit, second output qubit) for input |+⟩|0⟩: 1/2 + 1/4ω + -1/4ω³`,
i.e. $\tfrac12 + \tfrac{\sqrt2}{4}$.

### 6.10 Simulating one input: `--emit sim --input SPEC`

With `--input SPEC`, the simulator (`Qif/Simulate.lean`) prepares one specific program input,
runs the synthesized channel with every α in $|1\rangle$ and every preparation qubit in
$|0\rangle$, traces out the ζ's, and prints the header, the output density matrix, the outcome
probabilities, the Z/X marginals of every output qubit, and cross-checks.

**SPEC grammar.** `SPEC` describes the state of the program-input register:

- **one character per program-input qubit**, in the big-endian order of the `prog` input wires
  (the $\Gamma^{\sharp+}$ ports first, then the parameters of `main`; this is the order of the
  `prog input` lines of the OpenQASM and flat listings):

  | Character | State |
  |---|---|
  | `0` | $\lvert0\rangle$ |
  | `1` | $\lvert1\rangle$ |
  | `+` | $\lvert+\rangle = (\lvert0\rangle + \lvert1\rangle)/\sqrt2$ |
  | `-` (or the Unicode minus `−`) | $\lvert-\rangle = (\lvert0\rangle - \lvert1\rangle)/\sqrt2$ |

- **`#k`**: the computational basis state with index `k` of the whole program-input register
  (big-endian);
- **the empty string** `""` for programs without program inputs (for example `bell.qif`).

Environment inputs and preparation qubits are always prepared automatically; `SPEC` covers only
the `prog` inputs.

```sh
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

```text
Exact simulation of the synthesized channel on a concrete input (arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : c (q[6]), x (q[7])
input state     : |+⟩ ⊗ |0⟩  (c = |+⟩, x = |0⟩)
environment     : 6 α input(s) prepared in |1⟩; 6 ζ sink(s) traced out (never measured)
preparation     : 0 qubit(s) z prepared in |0⟩ (consumed by the circuit; no work register)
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

How to read it: the control output is `ret.1`, on `q[6]`, the same physical qubit as the input
`c`. Its X-basis marginal is $P(+) = 3/4$, the value derived in §1.5; $1/2$ would be the baseline
without interference between the two orders. The target `ret.0` is maximally mixed, and the only
coherence left in $\rho_{\rm out}$ is the $1/4$ between $|00\rangle$ and $|01\rangle$, i.e.
between the two control values when the target is $|0\rangle$. The columns $V|i\rangle$ of the
Stinespring isometry come from the same simulator as the Choi report, and
$\rho_{\rm out} = \sum_{i,j} \rho_{\rm in}[i,j]\,\mathrm{Tr}_{\zeta}(V|i\rangle\langle j|V^\dagger)$.

### 6.11 Programs with `while`: `--rounds R`

For a program that contains `while`, `qifc` runs the pipeline of chapter 5 (`Qif/While/`):
`Term.renum` extracts the root and loop templates, `compileStep` / `compileWhile` compile each
with the finite machine (`Qif.pipeline` via `Qif.normalizeExec`, then `Qif.lower` and `homeFixup`),
`unfold` extends the call frontier one layer per round up to `--rounds R` (default `4`), and
`Qif/While/Emit.lean` emits or simulates the SWAP-clock program for rounds `0 … R`. Every `--emit`
target except `qasm2` is available (`qasm2` rejects `while` programs because OpenQASM 2 does not
support the adaptive `if (halted == 0)` rounds):

| Target | Output for a `while` program |
|---|---|
| `qasm3` | adaptive OpenQASM 3: one block per round, ending with `halt_r = measure p[0];` |
| `flat` | the clock list `L_R` with wire roles, environment blocks, and round summaries |
| `stats` | sizes: root circuit, templates, round list sizes, `p`/`q` qubits, env blocks, sweep gates |
| `viz`, `svg` | the clock circuit, one section per round with wait SWAPs and `measure -> halt` on `p[0]` |
| `sim` | the exact round-by-round halting table and cumulative output state (optional `--measure-sites`) |
| `ir` | the elaborated program, root template, and loop templates (with `call0`, `call1`, … slots) |

The horizon `R` is a property of the *emitted* program only: the semantics is unbounded, and the
simulator reports exactly how much mass is still pending after round `R`.

#### Registers

| Register | Initial state | Role |
|---|---|---|
| `p[0]` | $\lvert1\rangle$ | running bit; measured at the end of every round into `halt_r` |
| `p[1] … p[J]` | $\lvert0\rangle$ | one wait bit per call site; **never measured** |
| data and environment qubits | $\lvert0\rangle$, then `x` on the α wires | program data, coins, α, ζ and the private blocks of logical calls |

#### Reading a clock program

Running `lake exe qifc examples/while_switch.qif --rounds 1 --emit qasm3` emits OpenQASM 3.0 for
rounds 0 and 1 (abridged comment header omitted; the full header lists wire roles, root
input/output layouts, and loop block `[1]` on `q[2..5]`):

```text
qubit[5] p;
qubit[6] q;
bit halted = 0;
bit halt_0;
bit halt_1;

// Named views of the program wires (aliases of q).
let prog_in_c = q[0];
let prog_in_x = q[1];
let prog_out_ret_0 = q[1];
let prog_out_ret_1 = q[0];

// clock: start running
reset p;
x p[0];

// loop environment blocks start in |0>.
reset q[2];
reset q[3];
reset q[4];
reset q[5];

// prog inputs: prepare the program input state here, on prog_in_c = q[0], prog_in_x = q[1].

// ===== round 0 =====
// sweep of L_0: 4 instructions (2 data gates, 2 waits, 2 frontier)
negctrl @ swap q[0], p[0], p[1];
ctrl @ negctrl @ z p[0], q[0], q[1];
ctrl @ ctrl @ z p[0], q[0], q[1];
ctrl @ swap q[0], p[0], p[2];
halt_0 = measure p[0];
halted = halt_0;

// ===== round 1 =====
if (halted == 0) {
  // unfold: new environment blocks of round 1
  //   [1] (template 0): q[2..5]
  x q[2];
  x q[3];
  x q[4];
  x q[5];
  // sweep of L_1: 20 instructions (16 data gates, 4 waits, 2 frontier)
  negctrl @ swap q[0], p[0], p[1];
  ctrl @ negctrl @ x p[0], q[0], q[3];
  ctrl @ negctrl @ h p[0], q[0], q[3];
  ctrl @ negctrl @ cx p[0], q[0], q[3], q[2];
  ctrl @ negctrl @ negctrl @ x p[0], q[0], q[3], q[4];
  ctrl @ negctrl @ negctrl @ swap p[0], q[0], q[3], q[4], q[5];
  ctrl @ negctrl @ ctrl @ x p[0], q[0], q[3], q[1];
  negctrl @ ctrl @ swap q[0], q[5], p[0], p[3];
  ctrl @ negctrl @ swap p[0], q[0], q[4], q[3];
  ctrl @ negctrl @ z p[0], q[0], q[1];
  ctrl @ ctrl @ z p[0], q[0], q[1];
  ctrl @ swap q[0], p[0], p[2];
  ctrl @ ctrl @ x p[0], q[0], q[3];
  ctrl @ ctrl @ h p[0], q[0], q[3];
  ctrl @ ctrl @ cx p[0], q[0], q[3], q[2];
  ctrl @ ctrl @ negctrl @ x p[0], q[0], q[3], q[4];
  ctrl @ ctrl @ negctrl @ swap p[0], q[0], q[3], q[4], q[5];
  ctrl @ ctrl @ ctrl @ x p[0], q[0], q[3], q[1];
  ctrl @ ctrl @ swap q[0], q[5], p[0], p[4];
  ctrl @ ctrl @ swap p[0], q[0], q[4], q[3];
  halt_1 = measure p[0];
  halted = halt_1;
}
```

Line by line, against chapter 5:

- **Every data gate has `ctrl @ … p[0]` first.** That is rule (8): gates act only on the running
  amplitude. `ctrl @ negctrl @ z p[0], q[0], q[1]` is $Z^{q=0}$ of §5.12 (`Z` on target `q[1]`
  when running and control `q[0]` is $|0\rangle$).
- **Wait SWAPs have no `p[0]` control.** `negctrl @ swap q[0], p[0], p[1]` is
  $\mathsf{wait}_1^{q=0}$: guarded only by `q[0] = 0`, it swaps `p[0]` and `p[1]`. Round 0 has
  two waits, at sites `p[1]` (order 0, before `Z`) and `p[2]` (order 1, after `Z`).
- **Old instructions reappear.** Round 1 starts with `negctrl @ swap q[0], p[0], p[1]`, which
  *releases* the order-0 amplitude parked at `p[1]` in round 0.
- **The new layer (one logical block `[1] = q[2..5]`).** At the start of round 1, its four α
  wires `q[2..5]` are prepared in $|1\rangle$ (`x q[2] … x q[5]`). Right after `p[1]` comes the
  dilated body of `F` under `q[0] = 0`: the coin `H |0⟩` on `q[3]` (`x` then `h`, copied into
  `q[2]`, classical `if` selecting `q[4..5]`), `CX` onto `q[1]`, the new continue wait on `p[3]`
  under `q[0] = 0 ∧ q[5] = 1`, and the `homeFixup` SWAP on `q[4], q[3]` keeping the loop state
  back on `q[1]`. After `p[2]` comes the same body under `q[0] = 1`, **acting on the exact same
  environment block `q[2..5]`** (one logical call `[1]`), with its own physical site `p[4]`.
- **One measurement per round.** `halt_r = measure p[0];` is the only measurement. The result is
  read from `prog_out_ret_0 = q[1]` and `prog_out_ret_1 = q[0]` once `halted == 1`; the wait bits
  and loop environment blocks are never measured.

#### The flat clock listing

`lake exe qifc examples/while_switch.qif --rounds 2 --emit flat` prints the template summary,
the allocated blocks (`[1]` on `q[2..5]` in round 1; `[1.0]` on `q[6..9]` in round 2), the sizes
of `L_0 … L_2`, and the instruction list `L_2` (selected lines shown below):

```text
; source: examples/while_switch.qif
; program type: (Q ⊗ Q) ⊸ Q ⊗ Q
; pipeline: dilate → simplify → compile (root and loop templates) → lower → unfold → SWAP clock
while program: rounds 0 … 2; L_2: 36 instructions (30 data gates, 6 waits, 2 frontier); 10 data qubits, 6 wait site(s), 2 environment block(s)
root circuit: 2 qubits, 4 gates (0 swaps), at most 1 control(s) per gate (slots as frontier waits)
…
; environment blocks (logical address: qubits, template, round):
;   [1]: q[2..5], template 0, round 1, alpha (|1>): q[2], q[3], q[4], q[5]
;   [1.0]: q[6..9], template 0, round 2, alpha (|1>): q[6], q[7], q[8], q[9]
; the list L_2 (round r sweeps L_r: a gate runs under p0 = 1 and its controls, wait#j is
;   SWAP(p0, pj) under its controls):
 1  negctrl(q0) wait#1
 2  negctrl(q0) x q3
…
 8  negctrl(q0) ctrl(q5) wait#3
…
15  negctrl(q0) ctrl(q5) ctrl(q9) wait#5   frontier: call [1.0.0] → template 0 on q1
16  negctrl(q0) ctrl(q5) swap q8 q7
17  negctrl(q0) swap q4 q3
18  negctrl(q0) z q1
19  ctrl(q0) z q1
…
```

#### Statistics

`lake exe qifc examples/while_switch.qif --rounds 4 --emit stats` prints:

```text
type        : (Q ⊗ Q) ⊸ Q ⊗ Q
parameters  : c, x
pipeline    : dilate → simplify → compile (root and loop templates) → lower → unfold → SWAP clock
root        : 2 qubits, 4 gates (0 swaps), at most 1 control(s) per gate; 0 α, 0 ζ, 0 zero
templates   : 1
  template 0: state Q (1 qubit(s)), 4 α + 0 zero input(s) per instance, 8 gates, 1 slot(s) {0 → template 0}
rounds      : 0 … 4
  L_0: 4 instructions (2 data gates, 2 waits, 2 frontier), 2 data qubits, 2 wait site(s)
  L_1: 20 instructions (16 data gates, 4 waits, 2 frontier), 6 data qubits, 4 wait site(s)
  L_2: 36 instructions (30 data gates, 6 waits, 2 frontier), 10 data qubits, 6 wait site(s)
  L_3: 52 instructions (44 data gates, 8 waits, 2 frontier), 14 data qubits, 8 wait site(s)
  L_4: 68 instructions (58 data gates, 10 waits, 2 frontier), 18 data qubits, 10 wait site(s)
qubits      : 11 position (p) + 18 data (q) = 29
env blocks  : 4 (one per logical call address)
sweep gates : 180 in all rounds (+ 5 measurement(s) of p[0])
```

#### The clock diagram

`--emit viz` draws one section `=== round r: sweep of L_r (…), then measure p0 ===` per round
with position rows `p0 |1⟩ running` (ending with `measure → halt`) and `pj |0⟩ wait#j` on top,
followed by `q` data and environment rows. A data gate has `●` on `p0`; a wait SWAP has `×` on
`p0` and `pj`, joined only to its guard controls, and **no** control on `p0`. `--emit svg`
draws all rounds as one standalone SVG circuit diagram.

#### The round-by-round simulation

`--emit sim --input SPEC --rounds R` executes the unfolded SWAP clock exactly in ℚ(ζ₈) and prints:

1. a header with the input state, output qubit mapping (`the same physical qubit as input …`),
   clock wait-site count, and loop environment block count;
2. a **halting table** (`round`, `P(return in r)`, `P(returned by r)`, `pending after r`);
3. the cumulative unnormalised **returned density matrix** (whose trace equals `P(returned by r)`);
4. the per-qubit Z/X **marginals** jointly with returning, the round-by-round **partial sums**
   `P(returned by round r ∧ output qubit = +)`, and the **conditional probabilities** given
   returning by round `R`;
5. an exact conservation check `P(returned by round R) + pending mass = 1`.

Complete output of `lake exe qifc examples/while_nested.qif --rounds 4 --emit sim --input "0"`:

```text
Exact simulation of the clocked program, rounds 0 … 4 (SWAP clock; arithmetic in ℚ(ζ₈) = ℚ(√2, i)).
program inputs  : arg (q[0])
input state     : |0⟩
program outputs : ret (q[0], the same physical qubit as input arg)
clock           : p[0] running, 25 wait site(s) by round 4; each round sweeps L_r and measures p[0] only
environment     : root 0 α / 0 ζ / 0 zero; 10 loop environment block(s) (one per logical call address)

Halting statistics (p[0] = 1 at the end of the sweep of round r):
  round  P(return in r)  P(returned by r)  pending after r
  0      0 ≈ 0.000000    0 ≈ 0.000000      1 ≈ 1.000000
  1      0 ≈ 0.000000    0 ≈ 0.000000      1 ≈ 1.000000
  2      1/4 ≈ 0.250000  1/4 ≈ 0.250000    3/4 ≈ 0.750000
  3      1/8 ≈ 0.125000  3/8 ≈ 0.375000    5/8 ≈ 0.625000
  4      1/8 ≈ 0.125000  1/2 ≈ 0.500000    1/2 ≈ 0.500000

Returned state of the program outputs, summed over rounds 0 … 4 (unnormalised; trace = P(returned by round 4)):
       |0⟩  |1⟩
  |0⟩  3/8  0
  |1⟩  0    1/8
trace = 1/2 ≈ 0.500000

Marginals of each output qubit, jointly with returning by round 4 (Z basis: P(0), P(1); X basis: P(+), P(−)):
  ret (q[0], the same physical qubit as input arg):
    Z basis: P(0) = 3/8 ≈ 0.375000    P(1) = 1/8 ≈ 0.125000
    X basis: P(+) = 1/4 ≈ 0.250000    P(−) = 1/4 ≈ 0.250000

Partial sums P(returned by round r ∧ output qubit = +):
  round  ret
  0      0
  1      0
  2      1/8
  3      3/16
  4      1/4

Conditional on returning by round 4 (divide by 1/2):
  ret (q[0], the same physical qubit as input arg): P(0 | returned) = 3/4 ≈ 0.750000    P(+ | returned) = 1/2 ≈ 0.500000

Checks:
  P(returned by round 4) + pending mass = 1 (pending mass 1/2, computed from the pending state)
```

The halting masses `0, 0, 1/4, 1/8, 1/8` are the coefficients of $u^2/(4 - 2u - u^2)$ (§5.13).

### 6.12 Kernel-checked `while` benchmarks and `lake exe smoke`

All four benchmarks of §5.13 (`switch`, `two`, `nested`, `mixed`) are also encoded as compact sparse
clock lists in `QifProof/While/CheckWhileClock.lean` and checked through round `8` by Lean's
kernel (`decide +kernel`), alongside surface-to-clock pipeline checks on `examples/while_*.qif` in
`QifProof/Test/While.lean`. Running `lake exe smoke` checks both the finite SWITCH (`3/4` vs
`1/2`), all 16 finite regression tests, and the round-8 `while` SWITCH summary:

```text
while SWITCH (rounds 0..8): halted = 255/256, pending = 1/256, P(+ ≤ 8) = 85/128, P(+ | returned) = 2/3, measured-sites P(+ ≤ 8) = 255/512
```

### 6.13 Recipes

| Task | Command |
|---|---|
| Compile to OpenQASM 3 | `lake exe qifc prog.qif > prog.qasm` |
| Target an OpenQASM 2 toolchain | `lake exe qifc prog.qif --emit qasm2 > prog.qasm` |
| Inspect how a program elaborated | `lake exe qifc prog.qif --emit ir` |
| Measure the effect of the simplifier | compare `--emit stats` with and without `--no-simplify` |
| Check that a program is the channel you expect | `--emit sim` and compare the Choi matrix |
| Compute a probability for one input | `--emit sim --input "+0"` |
| Draw the circuit | `--emit viz` (narrow terminal: `--width 60`), or `--emit svg --out c.svg` |
| Emit a `while` program for 5 rounds | `lake exe qifc loop.qif --rounds 5 > loop.qasm` |
| See how fast a loop halts | `lake exe qifc loop.qif --rounds 10 --emit sim --input "0"` (read `P(pending_r)`) |
| See the wait SWAPs | `lake exe qifc loop.qif --rounds 1 --emit viz` |
| Watch the interference disappear | add `--measure-sites` to the `while_switch.qif` simulation: `85/128` becomes `255/512` |
| Run the finite and `while` smoke suite | `lake exe smoke` |
| Save any output to a file | `--out FILE` |
| Port a program from the LICS paper | add `#dialect lics` (or pass `--dialect lics`) |
| Write a first-order QC-QC program | `#dialect qcqc`; `qif` then returns `Q ⊗ P` |

---

## 7 Formal proof guide

This chapter is a map of the proofs: where each claim of chapters 1–6 is stated, how the proofs
are organised, how to check that nothing is assumed, and how to reproduce every number.

### 7.1 Layout of `QifProof/`

The compiler (`Qif/`) contains only definitions and executable code. Every proof lives in
`QifProof/`, which imports `Qif/` and is never imported by it.

| Directory | Contents |
|---|---|
| `QifProof/Algebra/` | finite sums of scalars (`Sum.lean`) |
| `QifProof/Linear/` | basis vectors over port lists (`Basis`), matrices (`Mat`: product, adjoint, Kronecker, unitarity), block matrices and multiplexers (`Block`), direct sums (`DSum`), wire permutations (`Perm`) |
| `QifProof/Circuit/` | gate matrices and their unitarity (`Gate`), the semantics of structured circuits (`Semantics`), phase-exact multiplexer correctness (`Mux`), the flat lowering (`Lower`) |
| `QifProof/Semantics/` | the pure Q-mode semantics (`Pure`), assignments and amplitudes (`Asn`), the simplifier (`Simplify`), the CPM semantics and dilation (`CPM`), adequacy of the dilation (`Adequacy`) |
| `QifProof/Dilate.lean` | typing of the dilation (`dilate_typed`, `dilate_quantum`) |
| `QifProof/Sim.lean` | the exact simulator equals the matrix semantics |
| `QifProof/Machine/` | the side-output machine: witness tensors, rule soundness, logical relation, determinism, preparation, the headline theorems (§7.4) |
| `QifProof/While/` | the `while` calculus and the SWAP clock (§7.6) |
| `QifProof/Test/` | kernel-checked computations: the SWITCH, its adequacy, the lowering, the parser and checker, the regression suite, the worked traces (§7.5) |
| `QifProof/Audit.lean` | `#print axioms` for every headline theorem and test (§7.9) |

**Style.** There is no Mathlib. Scalars are an arbitrary commutative ring `K` with an
involution (`Lean.Grind.CommRing K` plus `star`), so the amplitude theorems hold for ℂ, for
ℚ(ζ₈) and for any other such ring at once; exact tests instantiate `K := QOmega`. Matrices are
indexed by basis vectors of port lists (`Mat K xs ys`), not by numbers, so that the tensor
structure of wires is in the types. Computations in `QifProof/Test/` and
`QifProof/While/CheckWhileClock.lean` are checked by the kernel with `decide`-style reductions
(`by rfl`, `by decide`) — never `native_decide`.

### 7.2 Scalars, matrices and circuits

| Claim | Theorem(s) | File |
|---|---|---|
| ℚ(ζ₈) is a commutative ring; its norm is non-negative and vanishes only at 0 | `QOmega.instCommRing`, `QOmega.normSq_nonneg`, `QOmega.normSq_eq_zero_iff` | `Qif/Algebra/QOmega.lean` |
| adjoint laws | `Mat.adj_mul`, `Mat.adj_id`, `Mat.adj_adj` | `QifProof/Linear/Mat.lean` |
| unitaries are closed under product, Kronecker product, multiplexing, adjoint and direct sum | `Mat.Unitary.mul`, `.kron`, `.mux`, `.adj`, `.dsum` | `QifProof/Linear/` |
| every gate is unitary | `Gate.unitary` | `QifProof/Circuit/Gate.lean` |
| every circuit denotes a unitary; a controlled circuit denotes the controlled matrix | `Circuit.denote_unitary`, `Circuit.denote_ctrl` | `QifProof/Circuit/Semantics.lean` |
| the multiplexer is phase-exact on every basis input and on `|+⟩` | `Circuit.muxGate_apply`, `muxGate_ket`, `muxGate_plus`, `muxGate_denote_qubit` | `QifProof/Circuit/Mux.lean` |
| the lowering runs, places the wires as announced, and preserves the matrix | `lower_run`, `lower_layout`, `lower_denote`, `lower_denote_eq` | `QifProof/Circuit/Lower.lean` |
| the sparse simulator computes the matrix semantics | `Sim.run_spec`, `Sim.apply_eq_denote`, `Sim.apply_get`, `Sim.apply_basis`, `Sim.apply_batch` | `QifProof/Sim.lean` |

The adjoint appears here only on the **specification** side: it is needed to *state* unitarity
and the CPM semantics ($U\rho U^\dagger$), never to build a circuit. The section header of
`Audit.lean` says so explicitly ("used only by the specification side").

### 7.3 Terms, simplification and dilation

| Claim | Theorem(s) | File |
|---|---|---|
| the judgment is quantum everywhere after dilation | `Term.judgment_quantum`, `Term.quantumEverywhere`, `dilate_typed`, `dilate_quantum`, `Program.dilated_quantum` | `QifProof/Dilate.lean`, `QifProof/Semantics/` |
| simplification keeps the context and the pure semantics | `simplify_ctx`, `Term.sem_substAt`, `Term.sem_beta`, `Term.sem_pairBeta`, `Term.sem_pushMux`, `denoteQ_simplify`, `sem_simplify` | `QifProof/Semantics/Simplify.lean` |
| dilation is correct for the CPM semantics | `measBody_tensor`, `ketBody_tensor`, `drain_norm`, `tensor_cif`, `cpm_dilateM`, `cpm_eq_dilate` | `QifProof/Semantics/CPM.lean`, `Adequacy.lean` |

`cpm_eq_dilate` is the equation of §1.3: the CPM semantics of a C-mode term is the
environment-weighted doubled amplitude of its dilation, with the α inputs in $|1\rangle$, the ζ
sinks summed over, and (after the preparation pass) the preparation qubits in $|0\rangle$.

### 7.4 The side-output machine, file by file

The machine proofs follow `seq-progress.tex` pp. 10–14. The data and the machine are in
`Qif/Machine/` (`Data`, `Rules`, `Stack`, `Prep`, `Circ`); the proofs are in
`QifProof/Machine/`:

| File | Role | Main results |
|---|---|---|
| `Bits.lean` | bit lists of assignments; sums over bit lists | `bits`, the split/append lemmas used by every rule |
| `Circ.lean` | the semantics of machine circuits `Circ.amp` over an arbitrary gate interpretation (`GateInterp`) | composition, parallel composition, wire permutations |
| `Witness.lean` | witness tensors `v.W i α o` of values and plans (pp. 13–14) | `Val.W_quote`, `Env.W_quote`, `seqIntro_W`, `Env.split_spec`, `Env.exch_spec` |
| `Spec.lean` | the specification `Cmd.Spec` of a command and the soundness of a run | `Runs.sound` |
| `SoundEval.lean` | the evaluation rules meet their specification | `evalRule_wp` |
| `SoundAp.lean` | application of a value to an argument (eq. (2)) | `apRule_wp` |
| `SoundInvoke.lean` | invocation of a plan (`post`, `keep`, `case`, the expose interface (9)) | `invokeRule_wp` |
| `SoundPlan.lean` | `bind` (4), `split` (5), `read` (11) | `bindRule_wp`, `splitRule_wp`, `readRule_wp`, `Cmd.rule_wp`, `Cmd.sound` |
| `Good.lean` | the logical relation of pp. 10–11 and its fundamental lemma; termination | `bind_good`, `split_good`, `quote_good`, `fundamental`, `normalize_runs` |
| `Exec.lean` | small steps, determinism and progress (p. 12) | `State.step_deterministic`, `State.step_eq_none_iff`, `exec_of_runs`, `exec_eq_of_runs`, `Runs.unique` |
| `PrepSem.lean` | the preparation pass (constant kets and injections become `zero` wires) | `sem_prep` |
| `Bridge.lean` | machine lists ↔ compiled circuits | `arrange_amp`, `Compiled.circ_denote` |
| `LowerOk.lean` | the lowering of a compiled circuit never fails | `Compiled.lower_ok` |
| `DaggerFree.lean` | gate provenance: every emitted gate is a source gate or a permutation | `Runs.sound_gen`, `Cmd.rule_gates`, `DaggerFree.gates_prep`, `normalize_gates` |
| `Root.lean` | the headline theorems | below |

**How the proof goes.** The machine is a relation `Runs cmd D` ("command `cmd` runs to the
circuit `D`"). Soundness is proved *rule by rule*: each command has a weakest-precondition
lemma (`…Rule_wp`) saying that, if its sub-runs meet `Cmd.Spec`, so does the rule;
`Runs.sound` lifts this to whole runs. The specification is stated with witness tensors: a value
$V \in V_A(n,e)$ is related to the amplitudes of the term it came from by its tensor
`v.W i α o`, and the balance $n = w(A) + e$ (1) is what makes the indices line up. Termination
is the fundamental lemma of a logical relation (`Good`): every well-typed term evaluates to a
*good* value, good values are closed under `bind`, `split` and `quote`, and so `normalize t`
always has a run (`normalize_runs`). `Exec.lean` connects the relation `Runs` to the executable
function `exec` with fuel: the step function is deterministic, a run gives an `exec` result for
all sufficient fuel, and the result is unique.

**The headline theorems** (`QifProof/Machine/Root.lean`):

| Theorem | Statement (informal) |
|---|---|
| `normalize_sound` | the normal list of a prepared derivation has the amplitudes of the derivation on the wires $\Gamma^+ Z a^- \to a^+ \Gamma^-$ |
| `normalize_correct` | with the preparation qubits in $\lvert0\rangle$, the normal list has the amplitudes of the source derivation |
| `compileQ_total` | for every well-typed Q-mode derivation there is a fuel bound beyond which compilation succeeds |
| `compileQ_unique` | the compiled list does not depend on the fuel |
| `compileQ_sem` | semantics preservation, assignment form |
| `compileQ_denote` | semantics preservation, matrix form: `c.circ.denote y (x ++ 0…0) = denoteQ t y x` |
| `pipelineQ_sem` | the same through optional simplification |
| `pipeline_adequate` | CPM adequacy: the CPM semantics of a C-mode derivation is the environment-weighted doubled amplitude of the compiled circuit of its dilation |
| `compileQ_lower` | the compiled circuit always lowers to a flat circuit with the same amplitudes on the placed wires |
| `pipeline_lower_adequate` | end-to-end CPM adequacy through `dilate → (simplify) → compile → lower` |
| `compileQ_gates`, `pipeline_gates` | dagger-freeness: every gate of the output is a gate of the source or a wire permutation |

These are **unconditional**: no hypothesis on the program beyond well-typedness, no fuel
assumption (`compileQ_total` provides it), and no assumption on the scalars beyond the ring
axioms.

### 7.5 Kernel-checked tests

| File | What is computed and checked by the kernel |
|---|---|
| `Test/SeqProgress.lean` | the worked traces I, II (and its instance) and III of `seq-progress.tex` pp. 15–17: `traceI_compiles`, `traceI_sem`, `traceII_compiles`, `traceII_sem`, `traceIIInst_compiles`, `traceIIInst_sem`, `traceIII_compiles`, `traceIII_sem`, and `injEx_zero` |
| `Test/Switch.lean` | the SWITCH: globals (`globals_Dx`), environment shape (`env_shape`), the Choi matrix against the Kraus operators (`simp_choi`, `raw_choi`), trace (`simp_traceSum`, `raw_traceSum`), $P(+) = 3/4$ (`simp_plus`, `raw_plus`), $1/2$ with swapped sinks (`simp_swapped`, `raw_swapped`), raw = simplified (`raw_eq_simp`), negative cuts (`raw_negCuts`, `simp_negCuts`) |
| `Test/SwitchAdequacy.lean` | the CPM adequacy of the SWITCH, evaluated |
| `Test/Lower.lean` | the flat lowering of the SWITCH: 8 qubits, 18 gates, 6 swaps, at most 2 controls (`switchSimp_lower`, `switchRaw_lower`) |
| `Test/Frontend.lean` | the parsed SWITCH (`switch_type`, `switch_simp_choi`, `switch_simp_plus`, `switch_raw_*`, `switch_elabProgram_ok`, `switch_negCuts`), the dialect mirror (`dialect_lics_new_mirror`, `dialect_lics_new_differ`), `choose_gate_choi`, `qcqc_choose_choi`, and one rejection test per error kind (`reject_premature_await`, `reject_premature_expose`, `reject_branch_mismatch`, `reject_unused`, `reject_duplicate`, `reject_bool_in_embed`, `reject_meas_in_embed`, `reject_higher_order_cif`, `reject_seq_binder`, `reject_qcqc_higher_order`, `reject_unbound`, `reject_type_mismatch`, `reject_parse_error`, `elabProgram_rejects`) |
| `Test/Regression.lean` | the 16 regression programs of the smoke run (`higherBeta_check`, `injection_check`, `castUnit_check`, `castArrow_check`, `fnSwitch_check`, `openSwitch_check`, `twoPending_check`, `relPhase_check`, `unequalWork_check`, `paddedArms_check`, `exposeMemory_check`, `assocAwait_check`, `interchange_check`, `nestedArrow_check`, `rectCut_check`, `muxApply_check`), each comparing the compiled circuit with the source semantics on all basis inputs; and three negative checks (`fnSwitchWrong_rejected`, `nestedArrow_negCuts`, `await_function_rejected`) |
| `Test/While.lean` | end-to-end surface-to-clock checks via `decide +kernel`: elaborated types and negative rejections (`reject_higher_order`, `reject_in_embed`, `reject_capture`, `reject_body_type`), inline `while_switch` agreement, compiler-to-proof bridge (`switch_compiles_and_bridges`), and exact clock simulation (`switch_rounds_8`, `switch_conditional_8`, `switch_measured_8`, `coin_rounds_6`, `two_rounds_6`, `nested_rounds_6`) |

### 7.6 The `while` proofs, file by file

The `while` development follows `while-progress.tex`. All files are in the namespace
`Qif.While`.

**`GradedLoop.lean` — the graded semantics.** Superoperators `SuperOp K xs ys` with sum,
composition `∘ₛ`, powers and the doubling `adjoin U` ($\rho \mapsto U\rho U^\dagger$); graded
series `Graded (SuperOp K xs xs) = Nat → SuperOp K xs xs` with graded composition `gComp` and the
shift `gShift` (multiplication by $u$).

| Theorem | Statement |
|---|---|
| `whileLoop_succ` | the defining recurrence $W_{k+1} = B_k + \sum_{i \le k} W_i \circ D_{k-i}$ |
| `whileLoop_fixpoint` | `whileLoop B D` solves $W = u\,B + u\,(W \circ_g D)$ — the graded loop equation $W(u) = uB(u) + uW(u)D(u)$ |
| `whileLoop_unique` | that solution is unique |
| `whileLoop_const`, `returnLe_const`, `returnLe_const_fixpoint` | for a constant step $(B_0, D_0)$: $W_{r+1} = B_0 \circ D_0^r$, $\mathrm{Return}_{\le n} = \sum_{r<n} B_0 \circ D_0^r$, and $S_{n+1} = B_0 + S_n \circ D_0$ |
| `telescoping_eq` | if $\mathrm{Tr}\,B(\sigma) + \mathrm{Tr}\,D(\sigma) = \mathrm{Tr}\,\sigma$, then $\sum_{r<m}\mathrm{Tr}(B D^r \rho) + \mathrm{Tr}(D^m\rho) = \mathrm{Tr}\,\rho$ |
| `telescoping_le` | the same with $\le$ for a trace-non-increasing step, on a $D$-invariant positive cone |
| `trace_adjoin_of_isometry` | doubling an isometry preserves the trace |

**`Clock.lean` — the clock algebra and the transfer identity.** The position register of
$1 + J$ qubits, one-hot states (`IsOneHot`, `oneHotBasis`), the sector of a position
(`sector`), the clock instructions `ClockInstr` (`gate` under `p₀ = 1 ∧ g`, `wait j g` as
`SWAP(p₀, p_j)` under `g`), lists of instructions and `DistinctSites`.

| Theorem | Statement |
|---|---|
| `swap0_invol`, `swap0_oneHot_zero/self/other` | `SWAP(p₀, p_j)` is an involution and moves the one-hot basis as expected |
| `ctrlGate_preserves_oneHot`, `waitGate_preserves_oneHot`, `applyList_preserves_oneHot` | every instruction, and every list, preserves the one-hot subspace |
| `sector_ctrlGate_zero`, `sector_ctrlGate_wait`, `sector_waitGate_zero`, `sector_waitGate_site`, `sector_waitGate_other` | the effect of a gate or a wait on each sector: gates act only on sector 0; a wait at $j$ exchanges sectors 0 and $j$ on its guard; a wait at another site leaves sector $j$ alone |
| `guardGate_unitary`, `ctrlRun_unitary`, `ctrlGate_unitary`, `waitGate_unitary` | every clock instruction is unitary |
| `ClockInstr.swapClock_recurrence` | the wait equation (9): right after a wait $(j, g)$ the parked amplitude is $P_g\,a_{\rm in}(r)$, and the running amplitude is $(I - P_g)\,a_{\rm in}(r) + P_g\,a_{\rm in}(r-1)$ |
| `ClockInstr.aAfter_eq_transferPoly`, `ClockInstr.roundReturned_eq_transferPoly` | the transfer identity (10): the amplitude returned in round $r$ is $[z^r]\,U_L(z)\,v_0$ |
| `polyMul_assoc`, `transferPoly_append`, `polyMul_gate_right`, `polyMul_wait_right` | the polynomial algebra behind (10), with the delay polynomial $D_g(z) = (I - P_g) + zP_g$ per wait |

**`Unfold.lean` — lazy unfolding.** Unfolding trees `UnfoldTree`
(`leaf | seq | waitFrontier | waitExpanded`), their flattening, guards (`WellGuarded`,
`allGuardedBy`), depths (`SiteAtDepth`, `MinFrontierDepth`), and one-layer expansion
`IsExpansion ΔJ t₀ t₁` which allocates `ΔJ` new sites and a fresh environment.

| Theorem | Statement |
|---|---|
| `wellGuarded_expansion` | expansion preserves well-guardedness |
| `earliest_arrival` | a wait site at depth $d$ is empty before round $d-1$, and its guarded output vanishes before round $d$ |
| `embedState_inOneHot`, `sector_embedState_*` | embedding a state into a larger register (new sites at 0, fresh environment) keeps the one-hot structure and every old sector |
| `unfolding_preservation` | for an expansion of a tree whose frontier is at depth $\ge n+1$: round entrances, end-of-sweep live states and returned amplitudes for every round $r \le n$ are those of the unexpanded tree, embedded |

**`Progress.lean` — the operational transition system.** The projectors `runningMat`
($p_0 = 1$) and `pendingMat` ($p_0 = 0$), the outcomes `haltReturn` and `contState`, the phases
`scan | measureP0 | extend`, configurations `MachineConfig` and their well-formedness `ConfigWF`,
and a round strategy `RoundStrategy` (the list, sites and environment for each round).

| Theorem | Statement |
|---|---|
| `runningMat_idem`, `pendingMat_idem`, `runningMat_mul_pendingMat`, `runningMat_add_pendingMat` | the two projectors are orthogonal and complete |
| `measurement_completeness` | $P_{\rm halt}^\dagger P_{\rm halt} + P_{\rm cont}^\dagger P_{\rm cont} = I$ |
| `trace_haltReturn_add_contState` | halted mass plus continuing mass equals the mass before measuring |
| `applyListMat_preserves_oneHotMat`, `contState_inOneHotMat`, `initMat_inOneHotMat` | density matrices stay supported on the one-hot subspace |
| `detStep_deterministic`, `detStep_preserves_wf`, `measureStep_preserves_wf` | the deterministic steps are deterministic and preserve well-formedness; so does the measurement |
| `scan_reaches_measureP0` | a sweep reaches the measurement in finitely many deterministic steps |
| `while_operational_progress` | every well-formed non-final configuration either has a unique deterministic step, or is at `measureP0` where both outcomes exist, preserve well-formedness and conserve trace |
| `zero_halting_still_progresses` | even when a round's halting mass is 0, the continuing branch advances to round $r+1$ with the full trace |

**`Adequacy.lean` — marked dilation and graded adequacy.** The round channel `roundChannel L e₀ r`,
the cumulative channel `cumulativeChannel L e₀ n`, the one-step operators `loopExitOp U e₀`
($B_0$) and `loopContOp U e₀` ($D_0$) of a loop step unitary `U`, and the clock program
`loopChain e₀ U N` of a single loop unfolded to depth `N`.

| Theorem | Statement |
|---|---|
| `marked_dilation_channel` | (7)+(10): for any list with distinct sites, the round-$r$ clock channel is $\mathrm{Tr}_{\rm env} \circ \mathrm{Dbl}([z^r]\,U_L(z))$, on every density matrix |
| `cumulativeChannel_eq_sum` | the cumulative channel is the sum of the round channels |
| `unfolding_preservation_mat` | the density-matrix form of `unfolding_preservation` |
| `loopStep_trace_preserving` | for a unitary step, $\mathrm{Tr}\,B_0(\sigma) + \mathrm{Tr}\,D_0(\sigma) = \mathrm{Tr}\,\sigma$ |
| `loopChain_distinctSites`, `transferPoly_loopChainPrefix` | the loop chain has distinct sites; its transfer coefficients are the exit coefficients for $r < m$ |
| `loopChain_roundChannel_eq_whileLoop` | round $r \le N$ of the clock equals the graded coefficient $W_{r+1} = B_0 \circ D_0^r$ |
| `returnLe_eq_gradedSum` | $\mathrm{Return}_{\le n} = \sum_{k \le n+1} W_k$: graded adequacy |
| `operational_trace_telescoping` | returned trace through round $n$ plus the pending trace $\mathrm{Tr}(D_0^{n+1}\rho)$ equals $\mathrm{Tr}\,\rho$ |
| `returnLe_monotone_loewner`, `returnLe_trace_le` | over ℚ(ζ₈), the partial return sums increase in the Löwner order and are trace-bounded |
| `returnInf_leastFixpoint` | the partial sums are below every positive monotone pre-fixpoint of $L \mapsto B_0 + L \circ D_0$: the limit is the least fixpoint $\mu L.(B + L \circ D)$ |

**`Bridge.lean` — compiler-to-proof bridge.** Connects the executable compiler (`Qif/While/Template.lean`,
`Qif/While/Clock.lean`) to the clock-algebra, polynomial-transfer, and marked-dilation theorems:

| Theorem | Statement |
|---|---|
| `unfold_sites_bound`, `unfold_sites_nodup` | for every `WProgram` and round `n`, every wait site in `unfold w n` lies in `1 … nSites` and is unique |
| `unfoldToClockInstrs_distinctSites`, `unfoldToClockInstrs_preserves_oneHot` | translating `(unfold w n).instrs` to `ClockInstr` satisfies `DistinctSites` and preserves one-hotness |
| `unfoldToClockInstrs_roundReturned_eq_transferPoly`, `unfoldToClockInstrs_marked_dilation` | every round of an unfolded `WProgram` computes $[z^r]\,U_L(z)$ and agrees with the marked-dilation channel |
| `compileStep_pipeline`, `compileWhile_root_pipeline` | every loop template and the root template satisfy `Qif.pipeline` |

**`CheckWhileClock.lean` — exact benchmarks.** A sparse exact evaluator for clock lists
(`evalSparse_*` lemmas prove that its normalisation and its step are correct), the four
benchmark lists through round 8, and the checks:

| Theorem | Statement |
|---|---|
| `distinctSites_{switch,two,nested,mixed}_8` | the four lists have distinct wait sites |
| `{switch,two,nested,mixed}_check_8` | the full round-by-round tables (halting, pending, `P(+)`) through round 8 |
| `switch_plus_1`, `_3`, `_5`, `_7` | $P(\text{halted by round } r, +) = 1/2, 5/8, 21/32, 85/128$ |
| `{switch,two,nested,mixed}_totals_8` | the totals of §2.6 (`255/256`, `1/256`, `85/128`; `247/256`, `9/256`, `55/64`; `201/256`, `55/256`; `1/2`, `1/2`) |
| `switch_measured_wait_1`, `_3`, `_5`, `_8` | with the wait site measured: $1/4, 7/16, 31/64, 255/512$ |
| `switch_measured_wait_lt_unmeasured` | $255/512 < 85/128$: measuring the wait site destroys the interference |

### 7.7 How the pieces fit together

The correctness argument of chapter 5 has three independent legs, and each has its file:

1. **Semantics.** The loop denotes the least fixpoint $\mu L.(B + L \circ D)$, computed as the
   graded series (`GradedLoop.lean`, `returnInf_leastFixpoint`).
2. **Clock algebra.** For any instruction list with distinct sites, the clock returns in round
   $r$ the coefficient $[z^r]U_L(z)$ (`Clock.lean`), and its channel is the traced doubled
   coefficient (`marked_dilation_channel`).
3. **Lazy unfolding.** Expanding the frontier one layer per round never changes an earlier round
   (`unfolding_preservation`), because a call at depth $d$ cannot be reached before round $d$
   (`earliest_arrival`).

For a first-order loop chain, (1)–(3) combine into `loopChain_roundChannel_eq_whileLoop` and
`returnLe_eq_gradedSum`. The operational reading — that the classical controller can always take
a step, and that measuring only $p_0$ is a complete instrument — is `Progress.lean`.

### 7.8 Scope of the `while` proofs

State the scope exactly when citing these results:

- **Proved in Lean** for arbitrary instruction lists with distinct sites: the clock algebra, the
  transfer identity, marked dilation, unfolding preservation, earliest arrival, measurement
  completeness and operational progress.
- **Proved in Lean** for first-order, constant-step loop chains: graded adequacy
  ($\mathrm{Return}_{\le n} = \sum_{k \le n} C_{M,k}$), trace telescoping, Löwner monotonicity
  and the least-fixpoint characterisation.
- **Paper proof** (`while-progress.tex`): graded adequacy for the whole language — `while` under
  higher-order control, loops in `qif` arms, nested loops — by induction on the unfolding,
  combining the finite machine's adequacy (chapter 4, proved in Lean) with the clock lemmas.
- **Kernel-checked numbers**: the four benchmarks through round 8, including the measured-wait
  comparison.
- `QifProof/While/Bridge.lean` proves that `compileStep` and `compileWhile` satisfy `Qif.pipeline`
  and that `unfold w n` always produces distinct, in-range wait sites satisfying `DistinctSites`,
  the transfer-polynomial identity, and marked dilation; `QifProof/Test/While.lean` checks the
  full surface-to-clock pipeline on the benchmark programs with `decide +kernel`. (As noted above,
  whole-language adequacy for arbitrary higher-order nested `while` bodies remains the paper proof
  of `docs/while-progress.tex`.)

### 7.9 The axiom audit

`QifProof/Audit.lean` prints the axioms of every headline theorem and every kernel-checked test
inside `#guard_msgs`:

```lean
/-- info: 'Qif.pipeline_adequate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms Qif.pipeline_adequate
```

`#guard_msgs` compares the message with the docstring; if a proof ever depended on another
axiom — `sorryAx` (a `sorry`), a custom `axiom`, or `Lean.ofReduceBool` (a `native_decide`) —
the message would change and **`lake build` would fail**. The allowed axioms are the three
standard ones (`propext`, `Classical.choice`, `Quot.sound`) or a subset (for example,
`await_function_rejected` uses only `[propext]`).

Sections of the file:

1. exact scalars ℚ(ζ₈);
2. dagger laws and unitarity (specification side only);
3. circuit semantics; `muxGate` phase-exact correctness;
4. exact simulator = matrix semantics;
5. the SWITCH (QC-QC / LICS), kernel-checked; the flat lowering of the SWITCH;
6. the regression suite;
7. judgments, dilation and simplification; pure semantics; CPM semantics;
8. the flat qubit lowering;
9. the surface language: the parsed SWITCH and the rejected programs;
10. machine: witness tensors; rule specifications; logical relation and termination; small
    steps, determinism and progress;
11. preparation, boundary and lowering bridges;
12. headline theorems: semantics preservation and CPM adequacy; dagger-freeness;
13. worked examples of `seq-progress.tex` pp. 15–17;
14. measured `while`: graded loop semantics, SWAP-clock algebra, unfolding preservation, operational
    progress, marked dilation & graded adequacy, compiler bridge (`Bridge.lean`), kernel benchmarks
    (`CheckWhileClock.lean`), and surface-to-clock pipeline tests (`Test/While.lean`).

Every finite and `while` headline theorem of §7.4–§7.6 is audited in `QifProof/Audit.lean` (over
100 `while`-related `#guard_msgs in #print axioms` checks alone). To check any theorem by
hand, open a scratch file in the project and write

```lean
import QifProof
#print axioms Qif.While.Graded.whileLoop_fixpoint
```

### 7.10 Reproducibility checklist

| Step | Command | Expected |
|---|---|---|
| clean build | `lake clean && lake build` | builds `Qif`, `QifProof` (including the audit), `smoke` and `qifc` with no error |
| no `sorry`, no `native_decide` | `grep -rn "sorry\|native_decide" Qif QifProof` | no proof uses either (matches only in comments, if any) |
| no custom axioms | `grep -rn "^axiom" Qif QifProof` | nothing |
| smoke test | `lake exe smoke` | every line ends with `true`; SWITCH `P(+) = 3/4`, swapped `1/2` |
| finite reference check | `python3 python/qcqc_bridge.py` (needs NumPy) | the floating-point values of §2.6 |
| `while` reference checks | `python3 python/check_while_clock.py` | the four summary lines of §2.6 |
| the CLI | `lake exe qifc examples/switch.qif --emit sim --input "+0"` | `P(+) = 3/4 ≈ 0.750000` for `ret.1` |
| the clock | `lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"` | halted `255/256`, pending `1/256` |

### 7.11 Theorem index

| Theorem | File | Chapter |
|---|---|---|
| `compileQ_total`, `compileQ_unique` | `QifProof/Machine/Root.lean` | 4.12 |
| `compileQ_sem`, `compileQ_denote`, `pipelineQ_sem` | `QifProof/Machine/Root.lean` | 1.8, 4.12 |
| `pipeline_adequate`, `pipeline_lower_adequate` | `QifProof/Machine/Root.lean` | 1.8, 4.12 |
| `compileQ_lower` | `QifProof/Machine/Root.lean` | 4.16 |
| `compileQ_gates`, `pipeline_gates`, `normalize_gates` | `QifProof/Machine/Root.lean`, `DaggerFree.lean` | 1.6 |
| `normalize_sound`, `normalize_correct`, `normalize_runs` | `QifProof/Machine/Root.lean`, `Good.lean` | 4.11 |
| `Runs.sound`, `Cmd.rule_wp`, `…Rule_wp` | `QifProof/Machine/Spec.lean`, `Sound*.lean` | 4.12 |
| `fundamental`, `bind_good`, `split_good`, `quote_good` | `QifProof/Machine/Good.lean` | 4.12 |
| `State.step_deterministic`, `Runs.unique` | `QifProof/Machine/Exec.lean` | 4.12 |
| `Val.W_quote`, `Env.split_spec`, `seqIntro_W` | `QifProof/Machine/Witness.lean` | 4.5–4.9 |
| `cpm_eq_dilate`, `sem_simplify` | `QifProof/Semantics/` | 1.3, 4.2–4.3 |
| `lower_denote_eq` | `QifProof/Circuit/Lower.lean` | 4.16, 6.5 |
| `Sim.run_spec`, `Sim.apply_eq_denote` | `QifProof/Sim.lean` | 6.9 |
| `SwitchTest.simp_plus`, `simp_swapped`, `simp_choi` | `QifProof/Test/Switch.lean` | 1.5, 6.9 |
| `traceI_sem`, `traceII_sem`, `traceIII_sem` | `QifProof/Test/SeqProgress.lean` | 4.13–4.15 |
| `whileLoop_fixpoint`, `whileLoop_unique` | `QifProof/While/GradedLoop.lean` | 5.2 |
| `telescoping_eq`, `telescoping_le` | `QifProof/While/GradedLoop.lean` | 5.11 |
| `swapClock_recurrence`, `aAfter_eq_transferPoly` | `QifProof/While/Clock.lean` | 5.9 |
| `earliest_arrival`, `unfolding_preservation` | `QifProof/While/Unfold.lean` | 5.10 |
| `measurement_completeness`, `while_operational_progress`, `zero_halting_still_progresses` | `QifProof/While/Progress.lean` | 5.8, 5.11 |
| `marked_dilation_channel`, `returnLe_eq_gradedSum`, `returnInf_leastFixpoint` | `QifProof/While/Adequacy.lean` | 5.11 |
| `unfold_sites_nodup`, `unfoldToClockInstrs_marked_dilation`, `compileWhile_root_pipeline` | `QifProof/While/Bridge.lean` | 5.3, 5.9, 7.6 |
| `switch_check_8`, `switch_plus_7`, `switch_measured_wait_lt_unmeasured` | `QifProof/While/CheckWhileClock.lean` | 5.12–5.14 |
| `switch_compiles_and_bridges`, `switch_rounds_8`, `switch_conditional_8` | `QifProof/Test/While.lean` | 6.12, 7.5 |

---

## 8 Appendix: glossary and file index

### 8.1 Glossary

| Term | Meaning |
|---|---|
| **α (environment input)** | a qubit prepared in $\lvert1\rangle$ that a dilated measurement or a classical value uses as its environment; wire role `alpha` |
| **ζ (environment sink)** | an output that carries environment away; traced out, never measured; wire role `zeta` |
| **preparation qubit** | a qubit `z` prepared in $\lvert0\rangle$ and consumed by the circuit (a constant ket or the zero inputs of `inj`); wire role `zero` |
| **width** $w(A)$ | $a^+ - a^-$: positive minus negative ports of a type |
| **side output** | an extra output wire $e$ of a value or plan $T_A(n, e)$, carrying what a negative port would otherwise have to return; it replaces the closure ancilla and its adjoint |
| **balance** | the invariant $n = w(A) + e$ of values and plans (eq. (1)) |
| **value** $V_A(n,e)$ | the machine's representation of a result of type $A$ on $n$ input and $e$ side-output wires |
| **plan** $T_A(n,e)$ | a deferred computation: `ret`, `pre`, `post`, `keep_k` or `case` |
| **bind** | substitution of a plan into a continuation (eq. (4)) |
| **split** | the splitting lemma (5): a plan of `A ◁ B` splits into a plan of `A` and a residual with $m = n - w(A) = e + w(B)$ |
| **quote / read** | quotation of a value into a plan (`Val.quote`), and read-back of a plan into a flat list, $n + a^- \to a^+ + e$ (eq. (11)) |
| **stack machine** | the six commands `eval`, `ap`, `bind`, `invoke`, `split`, `read` and their 13 client forms |
| **dilation** | the translation of a C-mode term into a Q-mode term with explicit environment |
| **negative cut port** | a negative port of a cut formula; counted by `--emit stats` and handled by side outputs |
| **logical call** $a$ | the address (word of slot numbers from the root) of one loop instance in the unfolding; owns one environment block; shared by every arm of a `qif` that uses it |
| **physical site** $j$ | one occurrence of a wait in the clock list; owns the wait bit $p_j$ |
| **wait** $\mathsf{wait}_j^g$ | the instruction `SWAP(p₀, p_j)` guarded by $g$ alone (no $p_0$ control): it parks the running amplitude and releases the parked one |
| **sweep** | one pass over the list $L_r$: gates under $p_0 = 1 \wedge g$, waits under $g$ |
| **round** | one sweep followed by the measurement of $p_0$ |
| **frontier** | the unexpanded suspended calls of the current list; expanded by one layer per round |
| **delay polynomial** | $D_g(z) = (I - P_g) + zP_g$, the effect of one wait on amplitudes graded by rounds |
| **transfer polynomial** | $U_L(z)$, the product of gates and delay polynomials along a list |
| **marked dilation** | the identity $\mathrm{Tr}_E\,\mathrm{Dbl}(V_{n,k}) = C_{M,k}$ relating round $k$ of the clock to the graded semantics |
| **graded series** | $W(u) = \sum_k W_k u^k$; $W_k$ is the part of the loop that returns in round $k$ |
| **pending mass** | $\mathrm{Tr}\,\rho$ minus the mass returned so far; exactly computed for each horizon |
| **horizon** | the last round `R` emitted or simulated (`--rounds R`) |

### 8.2 File index

| Path | Contents |
|---|---|
| `Main.lean` | the smoke test (`lake exe smoke`) |
| `Cli.lean` | the `qifc` command line |
| `Qif/Syntax.lean` | types, terms, judgments |
| `Qif/Frontend/`, `Qif/Frontend.lean` | lexer, parser, elaborator, dialects, error kinds |
| `Qif/ParamNames.lean` | parameter names of `main` for the printers |
| `Qif/Dilate.lean` | dilation of C-mode into Q-mode |
| `Qif/Simplify.lean` | the β/mux simplifier |
| `Qif/Machine/` | the side-output machine: `Data`, `Rules`, `Stack`, `Prep`, `Circ` |
| `Qif/Compiler.lean` | the pipeline (`compileQ`, `pipeline`, `Artifact`) |
| `Qif/Circuit/`, `Qif/Circuit.lean` | structured circuits and the flat lowering |
| `Qif/Channel.lean` | channels, Choi matrices |
| `Qif/Sim.lean`, `Qif/Simulate.lean` | the exact sparse simulator and the `--emit sim` reports |
| `Qif/Qasm.lean` | OpenQASM 3, OpenQASM 2 and flat printers |
| `Qif/Viz.lean` | the Unicode and SVG diagrams |
| `Qif/Algebra/` | ℚ(ζ₈) (`QOmega`) |
| `Qif/Examples/` | the built-in SWITCH and the regression programs |
| `Qif/While/Template.lean` | loop templates and slot numbering |
| `Qif/While/Clock.lean` | unfolding lists, environment blocks, the sweep |
| `Qif/While/Sim.lean`, `Qif/While/Emit.lean`, `Qif/While.lean` | round-by-round simulation and the `--rounds` emitters |
| `QifProof/Machine/`, `QifProof/While/`, `QifProof/Test/` | verified proofs, `Bridge.lean`, `CheckWhileClock.lean`, `Test/While.lean` (chapter 7) |
| `QifProof/Audit.lean` | `#print axioms` verification of all finite and `while` theorems (§7.9) |
| `examples/*.qif` | example programs; `examples/bad/` the error catalogue |
| `python/` | independent floating-point and exact rational reference checks |
| `docs/seq-progress.tex`, `docs/operational-semantics.ja.md` | the finite side-output machine |
| `docs/while-progress.tex`, `docs/while-progress.ja.md` | the measured `while` |
| `docs/architecture-plan.md` | the implementation plan |
| `docs/qcqc-qif-design.md` | the design note |

### 8.3 Equation index

| Eq. | Statement | Section |
|---|---|---|
| seq (1) | $n = w(A) + e$ | 4.5 |
| seq (2) | application interface | 4.5 |
| seq (3) | sequence value $\langle L \mid R\rangle$ | 4.5 |
| seq (4) | bind | 4.6 |
| seq (5) | split, $m = n - w(A) = e + w(B)$ | 4.7 |
| seq (6) | `assocL`/`assocR` | 4.8 |
| seq (7) | sequence intro $[\mathrm{keep}_d(T) \mid \mathrm{keep}_e(U)]$ | 4.8 |
| seq (8) | `let` on sequences | 4.8 |
| seq (9) | `expose` | 4.8 |
| seq (10) | choice $[\mathrm{case}(T_0, T_1) \mid J_Q]$ | 4.8 |
| seq (11) | read-back $n + a^- \to a^+ + e$ | 4.9 |
| while (1) | the C-mode `while` rule | 3.7, 5.1 |
| while (2) | $\llbracket\mathtt{while}\rrbracket = \mu L.(B + L \circ D)$ | 5.1 |
| while (3) | the graded series | 5.2 |
| while (4) | the loop template | 5.3 |
| while (5) | $\mathsf{wait}_j^g\{a\} \to \mathsf{wait}_j^g \cdot \mathrm{guard}_g(\mathrm{body}(a))$ | 5.6 |
| while (6) | $D_g(z) = (I - P_g) + zP_g$ | 5.6 |
| while (7) | $\mathrm{Tr}_E\,\mathrm{Dbl}(V_{n,k}) = C_{M,k}$ | 5.11 |
| while (8) | the sweep | 5.7 |
| while (9) | $a_i(r) = (I - P)\,a_{i-1}(r) + P\,a_{i-1}(r-1)$ | 5.9 |
| while (10) | $a_m(r) = [z^r]\,U_L(z)\,v$ | 5.9 |

*End of the manual.*
