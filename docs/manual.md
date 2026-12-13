# Qif User & Developer Manual

Welcome to the **Qif** manual. Qif is a verified Lean 4 compiler, OpenQASM synthesizer, circuit visualizer, and exact simulator for a quantum programming language combining **higher-order coherent control** ($\lambda_{\mathrm{qif}}$, [arXiv:2607.15926](https://arxiv.org/abs/2607.15926)) with **quantum measurement, classical control, and unbounded measured `while` loops** (from the companion QC-QC arXiv paper and research notes).

This manual covers both how to *write and run* Qif programs and how the *compiler and formal proofs* work under the hood.

---

## Contents

1. [Introduction & Core Ideas](#1-introduction--core-ideas)
2. [Getting Started](#2-getting-started)
3. [The Qif Surface Language](#3-the-qif-surface-language)
4. [Finite Compilation Without Adjoints](#4-finite-compilation-without-adjoints)
5. [Unbounded `while` & the Quantum SWAP Clock](#5-unbounded-while--the-quantum-swap-clock)
6. [Small-Step Operational Semantics (Inference Rules)](#6-small-step-operational-semantics-inference-rules)
7. [CLI Reference, OpenQASM, Visualizers & Exact Simulator](#7-cli-reference-openqasm-visualizers--exact-simulator)
8. [Formal Verification Guide (`QifProof`)](#8-formal-verification-guide-qifproof)

---

## 1. Introduction & Core Ideas

### Coherent Control vs. Classical Control

In a conventional quantum programming language, branching is classical: you measure a qubit to obtain a classical bit `b : Bool`, and then choose which quantum operations to execute next. Because `b` was measured, any superposition in the control qubit collapses before the branches run.

Qif supports **both** classical branching (`if b then M else N`) and **coherent quantum branching** (`qif c then M else N`), where `c : Q` remains an unmeasured qubit and the two branches execute in quantum superposition. Following $\lambda_{\mathrm{qif}}$, `qif` is **higher-order**: a `qif` expression can return *functions* (or channels) rather than only first-order quantum states.

Its typing rule reflects how the control qubit interacts with the branches:

$$\frac{\Delta_0 \vdash_Q c : Q \qquad \Delta_1 \vdash_Q t : A \qquad \Delta_1 \vdash_Q e : A}{\Delta_0, \Delta_1 \vdash_Q \mathsf{qif}(c, t, e) : A \triangleleft Q}$$

Notice two key features of this rule:
1. Both branches $t$ and $e$ use the **same** linear context $\Delta_1$ (disjoint from the control's context $\Delta_0$), because only one branch runs in each computational basis sector of $c$.
2. The result type uses the sequential connective $A \triangleleft Q$ instead of $A \otimes Q$. You cannot read out or discard the control qubit $c$ prematurely while the branch value of type $A$ still depends on it; once the left side has been reduced to first-order data, `await` turns $A \triangleleft B$ into $A \otimes B$.

### Why Sharing a Measured Channel Preserves Interference

The flagship example of higher-order coherent control is the **quantum SWITCH**. In `examples/switch.qif`, we define two measuring channels—`Dz` (complete dephasing in the $Z$-basis) and `Dx` (complete dephasing in the $X$-basis)—and place their composition order under the coherent control of a qubit `c`:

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

Why does `let f = Dz in let g = Dx in ...` come *outside* `embed { ... }`?
- In `C`-mode, `f` and `g` each instantiate `Dz` and `Dx` once, creating one measurement record wire (`ζ`) per channel instance.
- Inside `embed { ... }` (`Q`-mode), `f` and `g` are linear variables of type `Q ⊸ Q`. Both branches of `qif` invoke the *exact same* `f` and `g`, so both orders write their measurement records into the **same** environment wires.
- When `c` starts in $|+\rangle$ and `x` starts in $|0\rangle$, the two execution orders $g \circ f$ and $f \circ g$ interfere cleanly: the final control qubit `q` is measured in $|+\rangle$ with probability **$3/4$** (whereas an incoherent classical mixture or a buggy compiler that swaps environment registers by execution order yields $1/2$).

The exact same principle extends to **unbounded loops** (`examples/while_switch.qif`). Suppose `F : Q ⊸ Q` flips a fair coin on each iteration, applying $X$ and continuing on `true` or halting on `false`. Placing `F` and `Z` in a quantum SWITCH on input $|+\rangle \otimes |0\rangle$ yields a relative phase $(-1)^r$ between the two orders whenever the loop runs $r$ continuing steps, giving:

$$P(+) = \frac{1}{2} + \frac{1}{8} + \frac{1}{32} + \cdots = \frac{2}{3}.$$

Measuring *which* branch entered the loop at round 0 destroys this interference and drops $P(+)$ back to $1/2$.

### Overview of the Compilation Pipeline

For finite programs, `qifc` executes a five-stage verified pipeline (`Qif/Compiler.lean`, `Qif/Circuit/Lower.lean`):

```text
  source (.qif)
    │  Qif.Frontend (lex → parse → elaborate)
    ▼
  Term .c Γ A          (intrinsically typed Q/C derivation)
    │  Qif.dilate      (measurements, Bool, cif, globals → α, ζ)
    ▼
  Term .q Γ' A♯        (pure λ_qif over Γ♯ ++ α ++ ζ)
    │  Qif.simplify    (optional: mux-push + β; bypassed by --no-simplify)
    ▼
  Compiled Γ' A♯       (Qif.compileQ: prep → stack machine → read-back → arrange)
    │  Qif.lower       (structured Circuit → flat multi-controlled qubit gates)
    ▼
  FlatCircuit          ──▶ OpenQASM 3.0 / 2.0, flat, viz, svg, exact ℚ(ζ₈) sim
```

When a program contains `while`, `Qif/While/Template.lean` first numbers outermost loops and compiles the root and each loop step once via the finite pipeline (keeping loop calls as opaque `Gate.call` slots). `Qif/While/Clock.lean` then unfolds the frontier lazily round by round on the **SWAP clock**, emitting adaptive OpenQASM 3.0 or running the exact clocked simulator (`Qif/While/Sim.lean`).

---

## 2. Getting Started

### Prerequisites and Building

Qif targets **Lean 4.36.0** (pinned in [`lean-toolchain`](../lean-toolchain)) with zero external Lean packages. Install [elan](https://github.com/leanprover/elan), then run:

```sh
lake build
```

This builds the `Qif` compiler library, checks every formal theorem and kernel benchmark in `QifProof` (including the axiom audit in `QifProof/Audit.lean`), and builds two executables: `smoke` and `qifc`.

To run the smoke suite:

```sh
lake exe smoke
```

You should see:
- the finite quantum SWITCH (`examples/switch.qif`) passing both with and without simplification (`Choi = SWITCH: true`, `P(+) = 3/4`, swapped sinks `P(+) = 1/2`);
- all `16 × 2` regression cases passing (plus the negative control rejecting a swapped-sink SWITCH);
- the `while` SWITCH benchmark through round 8 (`halted = 255/256`, `pending = 1/256`, `P(+ ≤ 8) = 85/128`, `P(+ | returned) = 2/3`, `measured-sites P(+ ≤ 8) = 255/512`).

*(Note: `python/check_while_clock.py` requires only Python 3.10+ standard library.)*

### Compiling, Visualizing, and Simulating Your First Program

Compile the built-in `switch` example (or `examples/switch.qif`) to OpenQASM 3.0:

```sh
lake exe qifc examples/switch.qif
```

Check circuit statistics and view the Unicode diagram:

```sh
lake exe qifc examples/switch.qif --emit stats
lake exe qifc examples/switch.qif --emit viz --width 90
```

`--emit stats` reports:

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

Save an SVG diagram or run the exact $\mathbb{Q}(\zeta_8)$ simulator on input $|+\rangle \otimes |0\rangle$:

```sh
lake exe qifc examples/switch.qif --emit svg --out switch.svg
lake exe qifc examples/switch.qif --emit sim --input "+0"
```

Without `--input`, `--emit sim` computes and prints the full exact Choi matrix of a finite program.

For a program with `while`, use `--rounds R` (default `4`):

```sh
lake exe qifc examples/while_switch.qif --rounds 8 --emit stats
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"
lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0" --measure-sites
```

---

## 3. The Qif Surface Language

### Lexical Syntax (Unicode & ASCII)

Comments start with `--` and run to the end of the line. Every Unicode operator has an ASCII equivalent (`Qif/Frontend/Lexer.lean`):

| Construct | Unicode | ASCII |
| --- | --- | --- |
| Abstraction | `λx. t`, `λx => t` | `\x. t`, `fun x => t`, `fun x. t` |
| Tensor product | `A ⊗ B`, `(a ⊗ b)` | `A * B`, `(a * b)` |
| Sequential connective | `A ◁ B`, `(a ◁ b)` | `A <| B`, `(a <| b)` |
| Linear arrow | `A ⊸ B` | `A -o B` |
| Basis states | `\|0⟩`, `\|1⟩` | `\|0>`, `\|1>` |
| Postfix operator | `t \|> op` | `t \|> op` |

Identifiers start with an ASCII letter, `_`, or lowercase Greek letter (other than `λ`), and may continue with digits, `'`, or Unicode subscripts `₀`–`₉`.

### Types, Precedence, and Subclasses

Surface types (`STy`) compile to core types (`Ty` in `Qif/Syntax.lean`):

- `Q` — a single qubit (`qreg 1`);
- `qreg k` — a big-endian register of `k` qubits (`qreg 0` is isomorphic to `I`);
- `I` — the monoidal unit (in **type** position; in **term** position, `I` is the qubit identity `Q ⊸ Q`);
- `Bool` — classical Boolean (allowed only in `C`-mode);
- `A ⊗ B` — tensor product (right-associative);
- `A ◁ B` — sequential product (right-associative);
- `A ⊸ B` — linear function arrow (right-associative, lower precedence than `⊗` and `◁`).

Two predicates on types govern mode boundaries and control rules:
- **Quantum-only (`Ty.quantum`):** contains no `Bool`. Only quantum-only values may enter `embed { ... }`.
- **First-order (`Ty.fo`):** contains no `⊸`. Required for the left component of `await`, the tail of `expose`, the result of classical `if`, and the state type of `while`.

### Grammar Summary

From `Qif/Frontend/Parser.lean`:

```text
program ::= ('#dialect' ('lics' | 'new' | 'qcqc'))? def*
def     ::= 'def' IDENT (':' type)? '=' term
term    ::= term1 ('|>' postop)*
term1   ::= ('λ' | '\' | 'fun') patatom+ ('.' | '=>') term1
          | 'let' letpat '=' term 'in' term1
          | 'if' term 'then' term 'else' term1
          | 'qif' term 'then' term 'else' term1
          | 'while' patatom ('.' | '=>') term1
          | postop term1
          | atom+
postop  ::= 'await' | 'expose' | 'assocL' | 'assocR' | 'interch'
atom    ::= IDENT | 'meas' | 'true' | 'false' | KET | 'inj' NAT NAT | 'embed' '{' term '}'
          | '(' ')' | '(' term ')' | '(' term ':' type ')'
          | '(' term ('⊗' term)+ ')' | '(' term ('◁' term)+ ')'
letpat  ::= IDENT '◁' IDENT | '(' IDENT '◁' IDENT ')' | IDENT (':' type)? | patatom
patatom ::= IDENT | '(' ')' | '(' pat (':' type)? ')'
pat     ::= patatom ('⊗' pat)?
```

Tuple expressions `(a ⊗ b ⊗ c)` and `(a ◁ b ◁ c)` associate to the right. Notice that `|>` has the lowest precedence: `let h ◁ q = M in (h x ◁ q) |> await` parses as `(let h ◁ q = M in (h x ◁ q)) |> await`.

### Modes: `C`-Mode vs. `Q`-Mode

Top-level definitions (`def`) are checked in **`C`-mode** ($\Gamma; \Delta \vdash_C M : A$). Inside `embed { ... }`, terms are checked in **`Q`-mode** ($\Delta \vdash_Q M : P$).

| Construct | `Q`-mode | `C`-mode | Notes |
| --- | --- | --- | --- |
| `λ`, application, `()`, `⊗`, `let` | Yes | Yes | Linear variables used exactly once |
| Gates (`X`, `Y`, `Z`, `H`, `S`, `Sdg`, `T`, `Tdg`, `CX`, `CZ`, `SWAP`, `CCX`), `I`, `inj k K` | Yes | Yes | Automatically embedded when used in `C`-mode |
| `\|0⟩`, `\|1⟩` | Yes (`inj 0 1`) | Yes (`ket`) | In `Q`-mode uses a `z` qubit; in `C`-mode uses an `α` qubit |
| `qif`, `◁`, `let h ◁ q`, `await`, `expose`, `assocL`, `assocR`, `interch` | Yes | No | Write inside `embed { ... }` |
| `Bool`, `true`, `false`, `meas`, `if`, `while`, global `def` refs | No | Yes | Bind results to `Bool`-free variables before `embed { ... }` |

**Why the separation?** `Q`-mode represents pure coherent quantum operations. Allowing `meas` or `while` directly inside `embed { ... }` would obscure where measurements or loop allocations happen. Instead, you instantiate globals (`let f = Dz`) or define loops (`let f = F`) in `C`-mode, and then pass the bound linear variable `f : Q ⊸ Q` into `embed { ... }`. Because `Q ⊸ Q` is `Bool`-free, `Q`-mode treats `f` as an ordinary linear resource—even though `f` may measure or loop internally.

### Linear Resource Rules and Branch Agreement

Every bound variable (whether from `λ`, `let`, `let (a ⊗ b)`, `let h ◁ q`, or `while`) is **linear**: it must be used **exactly once**.
- Under `⊗`, `◁`, application `f x`, and `let x = M in N`, free variables are partitioned disjointly between premises.
- Under `qif c then t else e` and `if b then t else e`, the condition/guard is disjoint from the branches, while **both branches `t` and `e` must consume the exact same set of linear variables** (verified by unique binder IDs, regardless of syntactic order).
- Under `let h ◁ q = M in (N₁ ◁ N₂)`, `h` must be used in `N₁` and `q` must be used in `N₂`.

### Built-In Primitives and Combinators

- **Gates:**
  - Single-qubit (`Q ⊸ Q`): `X`, `Y`, `Z`, `H`, `S`, `Sdg`, `T`, `Tdg`, plus `I` (`Q ⊸ Q` identity).
  - Two-qubit (`Q ⊗ Q ⊸ Q ⊗ Q`): `CX`, `CZ`, `SWAP`.
  - Three-qubit (`Q ⊗ Q ⊗ Q ⊸ Q ⊗ Q ⊗ Q`): `CCX`.
- **Register injection:** `inj k K : qreg k ⊸ qreg K` (requires `k ≤ K`), zero-extending a `k`-qubit register to `K` qubits by prepending `K - k` fresh `|0⟩` qubits (`|i⟩ ↦ |0…0 i⟩`).
- **BV / $\lambda_{\mathrm{qif}}$ structural operators** (prefix or postfix with `|>`):
  - `await : A ◁ B ⊸ A ⊗ B` (requires `A.fo = true`)
  - `expose : (A ⊸ (B ◁ C)) ⊸ ((A ⊸ B) ◁ C)` (requires `C.fo = true`)
  - `assocL : (A ◁ B) ◁ C ⊸ A ◁ (B ◁ C)`
  - `assocR : A ◁ (B ◁ C) ⊸ (A ◁ B) ◁ C` (unrestricted!)
  - `interch : (A ◁ C) ⊗ (B ◁ D) ⊸ (A ⊗ B) ◁ (C ⊗ D)`
- **Measured loop (`C`-mode):**
  `while (x : X) => S` (the type annotation is optional when inferable, as in `while x => S`). Here `X` must be first-order, and `S : Bool ⊗ X` may reference only `x` and closed global definitions (no outer linear variables). On `false ⊗ y`, the loop terminates and returns `y`; on `true ⊗ y`, it feeds `y` to the next iteration.

### Dialects (`new`, `lics`, `qcqc`)

Place `#dialect new`, `#dialect lics`, or `#dialect qcqc` at the top of a `.qif` file (or override with `--dialect`). The dialect affects only how `qif c then t else e` elaborates:

| Dialect | `qif c then t else e` elaborates to | Result type |
| --- | --- | --- |
| `new` (default) | `mux c e t` (`then` = `\|1⟩`, `else` = `\|0⟩`) | `A ◁ Q` |
| `lics` | `mux c t e` (`then` = `\|0⟩`, `else` = `\|1⟩`) | `A ◁ Q` |
| `qcqc` | `swap (await (mux c e t))` (first-order `A` only, `then` = `\|1⟩`) | `Q ⊗ A` |

See [`examples/switch.qif`](../examples/switch.qif), [`examples/switch_lics.qif`](../examples/switch_lics.qif), and [`examples/qcqc_choose.qif`](../examples/qcqc_choose.qif).

### Troubleshooting Type Errors (`examples/bad/`)

The repository includes 12 negative test programs in `examples/bad/` illustrating every major static check:

| Error Kind | Cause | Example |
| --- | --- | --- |
| `LinearUnused` | Bound linear variable never used | `examples/bad/unused.qif` |
| `LinearDuplicate` | Linear variable used more than once | `examples/bad/duplicate.qif` |
| `BranchResourceMismatch` | `qif`/`if` arms consume different linear variables | `examples/bad/branch_mismatch.qif` |
| `BoolInQMode` | `Bool` value or `true`/`false` inside `embed { ... }` | `examples/bad/bool_in_embed.qif` |
| `MeasInQMode` | `meas` inside `embed { ... }` | `examples/bad/meas_in_embed.qif` |
| `HigherOrderCif` | Classical `if` returning a function type | `examples/bad/higher_order_cif.qif` |
| `PrematureAwait` | `await` on `A ◁ B` where `A` contains `⊸` | `examples/bad/premature_await.qif` |
| `SeqBinderMisuse` | In `let h ◁ q = M in (N₁ ◁ N₂)`, `h` or `q` used in wrong side | `examples/bad/seq_binder.qif` |
| `DialectError` | Higher-order `qif` under `#dialect qcqc` | `examples/bad/qcqc_higher_order.qif` |
| `WhileInQMode` | `while` written directly inside `embed { ... }` | `examples/bad/while_in_embed.qif` |
| `HigherOrderWhile` | `while` state type contains `⊸` | `examples/bad/while_higher_order.qif` |
| `WhileCapture` | `while` body captures an outer linear variable | `examples/bad/while_capture.qif` |

Other error kinds in `Qif/Frontend/AST.lean` include `GlobalInQMode` (instantiating a global directly inside `embed { ... }` instead of binding it outside first), `QOnlyInCMode` (`qif`, `◁`, `await`, `expose`, `assocL`, `assocR`, `interch` outside `embed`), `AmbiguousType`, `TypeMismatch`, `UnboundVar`, `DuplicateDef`, `NoMain`, and `ParseError`.

---

## 4. Finite Compilation Without Adjoints

How does Qif compile higher-order linear terms—like `qif c then (λy. g (f y)) else (λy. f (g y))`—into flat circuits using **only forward gates**, without ever building $U^\dagger$ or allocating closure ancillas? This chapter explains the side-output compilation algorithm formalized in [`docs/operational-semantics.pdf`](operational-semantics.pdf) (§4) and implemented in `Qif/Machine/`.

### Signed Ports and Why Input Width Alone Fails

Every type $A$ has **positive** qubit ports $a^+ = \text{Ty.pos } A$ (data flowing forward) and **negative** qubit ports $a^- = \text{Ty.neg } A$ (demand / inputs inside higher-order types):

$$
\begin{aligned}
(\mathsf{qreg}\ k)^+ &= k, & (\mathsf{qreg}\ k)^- &= 0, \\
I^+ = \mathsf{Bool}^+ &= 0, & I^- = \mathsf{Bool}^- &= 0, \\
(A \otimes B)^\pm &= A^\pm + B^\pm, & (A \triangleleft B)^\pm &= A^\pm + B^\pm, \\
(A \multimap B)^+ &= A^- + B^+, & (A \multimap B)^- &= A^+ + B^-.
\end{aligned}
$$

The **signed width** is $w(A) = a^+ - a^-$. So $w(Q) = 1$, $w(Q \multimap Q) = 0$, and for a curried two-argument function $D = Q \multimap (Q \multimap Q)$, $w(D) = -1$.

If a compiler insists that a value of type $A$ owns *only* $w(A)$ physical input wires (and zero extra outputs), two things break:
1. A function $H = Q \multimap Q$ has $w(H) = 0$, yet inside `qif c then X else H` the control qubit $c$ must travel through the computation and emerge later.
2. A value of type $D = Q \multimap (Q \multimap Q)$ has $w(D) = -1$, which cannot be represented as a bare input wire count at all.

### Side Outputs: $\mathcal{V}_A(n, e)$ and $\mathcal{T}_A(n, e)$

The solution (`Qif/Machine/Data.lean`) is to give every machine value $\mathcal{V}_A(n, e)$ and every computation plan $\mathcal{T}_A(n, e)$ **both** $n$ input wires **and** $e$ explicit **side outputs**—wires that the value or plan owes back to its surrounding context—satisfying the invariant:

$$n - e = w(A), \qquad \text{equivalently} \qquad n + a^- = a^+ + e.$$

With side outputs:
- Passing a control wire through $H = Q \multimap Q$ has $(n, e) = (1, 1)$.
- A value of type $D = Q \multimap (Q \multimap Q)$ with no inputs simply has $(n, e) = (0, 1)$: it returns one negative demand wire on its side-output list.
- An environment sink $\zeta : Q \multimap I$ has $a^+ = 0, a^- = 1$, so quoting it yields $(n, e) = (0, 1)$: one physical output wire, traced out at the end.

A plan `Plan A n e` has five constructors:
- `ret v` — return a value `v : Val A n e`;
- `pre P T` — prepend forward instruction list `P : Circ n` before plan `T`;
- `post T P` — append forward wire permutation/circuit `P : Circ e` to the side outputs of `T`;
- `keep k T` — bypass `k` wires directly from the last `k` inputs to the last `k` side outputs;
- `case T₀ T₁` — coherently branch on the last input wire (passing that control wire onward as the last side output).

Notice the target IR `Circ k` (`Qif/Machine/Circ.lean`):

```text
Circ k ::= id k | gate g | swap a b | seq c₁ c₂ | par c₁ c₂ | ctrl c₀ c₁
```

Every `gate g` is a forward gate from the source; `Circ` has no adjoint constructor.

### Preparation Pass (`Term.prep`)

Before the stack machine runs, `Term.prep` (`Qif/Machine/Prep.lean`) eliminates all `inj k K` nodes (and therefore Q-mode kets `|0⟩`, `|1⟩`). Each `inj k K` needs $r = K - k$ zero-initialized qubits, which `Term.prep` threads in as fresh `Q` variables `t.zctx` (sharing the block across `mux` branches). After `prep`, every subterm is injection-free and **balanced**: $w(\Gamma) = w(A)$.

### The Splitting Lemma (`split`) and Unrestricted `assocR` / `expose`

When compiling `assocR`, `assocL`, or `expose`, we hold a plan `T : Plan (A ◁ B) n e`—which may contain `pre`, `post`, `keep`, and `case` wrappers around `ret (seqv L R)`—and must split it into two sequential plans:

$$\mathsf{split} : \mathcal{T}_{A \triangleleft B}(n, e) \longrightarrow \mathcal{T}_A(n, m) \times \mathcal{T}_B(m, e), \qquad m = n - w(A) = e + w(B) \ge 0.$$

Why is $m \ge 0$ always guaranteed? By induction on `Plan`: at a `ret (seqv L R)` leaf, $L : \mathcal{T}_A(n, m)$ already exists with $m \ge 0$; across `case T₀ T₁`, both branches have the same type and input width $n$, so they split at the **exact same** middle width $m$. Splitting `(L₀, R₀)` and `(L₁, R₁)` lets us rebuild:
- first stage: `case L₀ L₁` (consuming the control on its last input and forwarding it on its last side output to the middle);
- second stage: `case R₀ R₁` (receiving that same control wire from the middle and forwarding it onward).

Because `split` works on *any* plan of type $A \triangleleft B$, **`assocL`**, **`assocR`**, and **`expose`** need no restriction on surrounding contexts:
- `expose` wraps $f : X \multimap (A \triangleleft F)$ (with $F$ first-order) into an `exposed` closure $h_f : \mathcal{V}_{X \multimap A}(n, e + F^+)$. When applied to an argument $v$, it applies $f$ to $v$, calls `split` on the resulting $\mathcal{T}_{A \triangleleft F}$ plan to get $(L, R)$, reads the first-order stage $R$ into a forward circuit `D` (since $F^- = 0$, $R$ needs no additional input beyond $m$), and attaches `D` to the side outputs of $L$ via `post`.

### Open Terms (`quote` / `read`), Dilation, and Simplification

- **Open terms:** Free variables in $\Gamma$ are instantiated by `Env.quote Γ`, where `Val.quote A : Val A A.pos A.neg` turns every positive port into an input and every negative port (including `formal A B` for function variables) into a side output. At the end, `read` turns the resulting `Plan` into a flat-ordered `Circ (n + A.neg)` acting on `n + A⁻ → A⁺ + e`.
- **Syntactic dilation (`Qif/Dilate.lean`):** Turns a `C`-mode term $\Gamma; \Delta \vdash_C M : A$ into a `Q`-mode term over $\Delta^\sharp, \vec{\alpha}: Q, \vec{\zeta}: (Q \multimap I) \vdash_Q M^\sharp : A^\sharp$:
  - `meas` becomes `λu. let v ⊗ e = CX (u ⊗ α) in (ζ e; v)` (with `α = |1⟩`, `e` is the complement of `u` and is sent to sink `ζ`).
  - `bconst b` and C-mode `ket b` become `α` (for `true`/`|1⟩`) or `X α` (for `false`/`|0⟩`).
  - Classical `if` wraps `mux` in `await`, routes the control bit to a fresh sink `ζ_D` (destroying coherence between the arms), and pads unequal branch environments using `drain` (routing unused `α`s to sinks and filling remaining sinks with `|0⟩`).
  - Global `def` references are instantiated inline (`glob`), giving each instantiation its own fresh `α`/`ζ` wires, whereas a `let`-bound variable used across both branches of a `qif` shares the exact same wire positions.
- **Optional simplification (`Qif/Simplify.lean`):** Runs bottom-up (up to 8 passes, bounded by `--budget`) applying three semantic-preserving rewrites:
  - **R1 (`mux`-push):** `let h ◁ q = mux c t e in (h x ◁ q) ↦ mux c (t x) (e x)` (provided `x` is disjoint from `c, t, e` and `q` passes straight through);
  - **R2 ($\beta$):** `(λy. M) N ↦ M[N/y]`;
  - **R3 (pair-$\beta$):** `let (y ⊗ z) = (M ⊗ N) in P ↦ P[M/y, N/z]`.
  For `examples/switch.qif`, simplification eliminates all 3 negative cut ports; even with `--no-simplify`, the stack machine compiles the unsimplified cuts to the exact same 8-qubit, 18-gate channel.

### The 6-Command Deterministic Stack Machine (`Qif/Machine/Stack.lean`)

All compilation rules in `Qif/Machine/Rules.lean` return a `Prog α` built from `ret` and `call cmd cont` over six commands: `eval`, `ap`, `bind`, `invoke`, `split`, and `read`. `State.step` pops/pushes continuation frames on a typed stack `Stack α γ`. At the root:

```lean
normalize t :=
  call (.eval t.prep t.injFree_prep (Env.quote (Γ ++ t.zctx))) fun T =>
  call (.read T) fun D => .ret D
```

Because `State.step` is a deterministic function and every well-typed derivation is proved terminating (`normalize_runs` via a logical relation in `QifProof/Machine/Good.lean`), compilation always finishes with a forward `Circ` whose gates are strictly a subset of the source gates.

---

## 5. Unbounded `while` & the Quantum SWAP Clock

How do you run an unbounded, measurement-driven loop *under coherent quantum control*—say, in both branches of a quantum SWITCH—without uncomputing completed loop prefixes and without measuring which branch is currently looping? This chapter explains the online SWAP-clock construction formalized in [`docs/operational-semantics.pdf`](operational-semantics.pdf) (§5) and implemented in `Qif/While/`.

### Typing and Graded Cost Semantics

`while` is a `C`-mode construct (`Term.cwhile` in `Qif/Syntax.lean`):

$$\frac{\Gamma; x : X \vdash_C S : \mathsf{Bool} \otimes X \qquad X\text{ first-order}}{\Gamma; \varnothing \vdash_C \mathsf{while}(x.\, S) : X \multimap X}$$

The state type $X$ must be first-order (`X.fo = true`; in addition, `Template.lean` checks `slotShape X`, meaning $X^\sharp$ normalizes to `qreg |X♯|`, which holds for all types built from `I`, `Bool`, `Q`, `qreg k`, and `⊗`, without `◁`). The loop body $S$ is closed except for $x$ and globals (`Γ`), so it cannot capture outer linear resources—any persistent state travels through $x$.

Denotationally, splitting $S$ into the exiting (`false`) CP map $B$ and continuing (`true`) CP map $D$, the loop denotes the least fixpoint:

$$W = \mu L.\,(B + L \circ D) = \sum_{r \ge 0} B \circ D^r.$$

To connect this denotation to round-by-round execution, we count **body entries** with a formal cost variable $u$ (every entry, including the exiting one and nested loop entries, costs 1):

$$W(u) = u\,B(u) + u\,W(u)\,D(u), \qquad W_0 = 0, \qquad W_{k+1} = B_k + \sum_{i+j=k} W_i \circ D_j.$$

A loop-free computation returns at cost $0$, a single loop exiting immediately costs $1$, and two sequential loops exiting immediately cost $2$.

### Templates, Logical Calls, and Wait Sites

`Qif/While/Template.lean` compiles a program with loops into a finite table `WProgram` containing a `RootCode` and one `TCode` per loop instance:
1. `Term.renum` numbers outermost `cwhile` nodes in preorder ($1, 2, \dots$), looking through `glob` instantiations. A loop bound once via `let f = F in ...` gets **one** slot even if `f` is invoked in both branches of a `qif`.
2. Each loop `while (x : X) => S` is turned into its one-step template (`stepTerm`):
   $$\lambda x.\ \mathsf{let}\ (b, y) = S[x]\ \mathsf{in}\ \mathsf{if}\ b\ \mathsf{then}\ \mathsf{next}(y)\ \mathsf{else}\ y$$
   where `next` is slot `0` and any inner loops inside $S$ become child slots `1 … m`.
3. Both the root and every loop template are dilated, optionally simplified, compiled by the finite stack machine, and lowered to flat circuits—treating every slot as an opaque gate `Gate.call i |X♯|`. A `homeFixup` permutation ensures each loop template returns its state $X^\sharp$ to the exact same local qubit positions it started on.

During unfolding (`Qif/While/Clock.lean`), the compiler maintains a crucial distinction between **two kinds of identifiers**:

| Identifier | What it owns | Shared across `qif` branches? |
| --- | --- | --- |
| **Logical call address `a`** (path of slot IDs from root, e.g. `[1]`, `[1, 0]`) | Measurement environment block (`α` and `z` qubits) | **Yes** — all uses of `f` share one record per round |
| **Syntactic wait site `j ≥ 1`** (position in the unfolded list `L_r`) | Wait-position bit $p_j$ | **No** — each call occurrence has its own wait bit |

This is why the two orders in `examples/while_switch.qif` interfere: both branches of `qif c then (λy. f (Z y)) else (λy. Z (f y))` map to the **same** logical call address `[1]` (sharing `q[2..5]` in round 1), while occupying **different** wait sites `p[1]` and `p[2]`.

### The SWAP Clock and Round-by-Round Execution

The position register $(p_0, p_1, \dots, p_J)$ is initialized to $|10\dots 0\rangle$ (`p₀ = 1` means *running*, `p_j = 1` means *waiting at site `j`*), and every instruction maintains the **one-hot invariant**.

In round $r$, the circuit sweeps the unfolded instruction list $L_r$ once (`Clock.sweep`):

| Instruction in $L_r$ | Emitted Gate | Why |
| --- | --- | --- |
| Data gate $G^g$ (guard $g$) | `G` controlled on **`p₀ = 1 ∧ g`** | Only the currently running amplitude advances through data gates |
| Wait site $\mathsf{wait}_j^g$ (guard $g$) | **`SWAP(p₀, p_j)` controlled on `g` *alone*** | **No `p₀ = 1` control!** Both parks an incoming running amplitude (`p₀ → p_j`) and resumes an amplitude already waiting at `p_j` (`p_j → p₀`) |

Look at why omitting `p₀ = 1` on $\mathrm{SWAP}(p_0, p_j)$ is the heart of the design:
- When a branch hits $\mathsf{wait}_j^g$ for the first time (with $p_0 = 1$ and $g$ true), the SWAP moves its amplitude from $p_0$ to $p_j$, parking it until the next round. While parked ($p_j = 1$), no data gate (`p₀ = 1`) and no other site's SWAP ($p_k \ne p_j$) touches it.
- On the next round's sweep, when execution reaches $\mathsf{wait}_j^g$ again, the *same* SWAP moves that parked amplitude back into $p_0 = 1$ so it enters the unfolded loop body immediately following $\mathsf{wait}_j^g$.
- Nothing is ever uncomputed. Tracking the running amplitude before and after a wait under guard projection $P_g$ yields the linear recurrence:
  $$a_{\mathrm{out}}(r) = (I - P_g)\,a_{\mathrm{in}}(r) + P_g\,a_{\mathrm{in}}(r - 1), \qquad a_{\mathrm{in}}(-1) = 0.$$

At the end of round $r$'s sweep:
1. Measure **only `p₀`** (`halt_r = measure p[0]`):
   - Outcome `1`: the program has halted; the output wires hold the return state and all environment and position wires are traced out.
   - Outcome `0`: the waiting state is kept intact.
2. **Lazy frontier extension ($L_r \to L_{r+1}$):** Every frontier wait $\mathsf{wait}_j^g\{a\}$ expands once into $\mathsf{wait}_j^g \cdot \mathsf{guard}_g(\mathsf{body}(a))$, allocating one fresh environment block per distinct frontier address `a` and fresh wait sites for the new body's slots. Existing sites and earlier rounds are never altered.

### Interference in `examples/while_switch.qif`

Running `lake exe qifc examples/while_switch.qif --rounds 8 --emit sim --input "+0"` shows exact halting probabilities $2^{-r}$ for $r = 1 \dots 8$ (cumulative halting mass $255/256$) and partial sums for $P(\text{halted by } r \land c = +)$:
- Rounds 1–2: $1/2$
- Rounds 3–4: $5/8$
- Rounds 5–6: $21/32$
- Rounds 7–8: $85/128$

Dividing $85/128$ by $255/256$ gives $P(+ \mid \text{halted by round } 8) = 2/3$ exactly. Passing `--measure-sites` destructively measures the position register after round 0 (learning whether the branch went to `p[1]` or `p[2]`), which collapses $P(+ \text{ by round } 8)$ from $85/128$ to $255/512$, i.e. $P(+ \mid \text{halted}) = 1/2$.

---

## 6. Small-Step Operational Semantics (Inference Rules)

Every layer of Qif's execution model is specified by an explicit small-step operational semantics formalized and proved sound in Lean 4. A self-contained academic presentation with complete BNF grammars, boxed inference figures, worked quantum SWITCH traces, and an axiom-audit table is compiled in [Operational Semantics Paper (PDF)](operational-semantics.pdf) ([LaTeX source](operational-semantics.tex)).

### 6.1 Source Quantum-Classical Small-Step SOS (`Qif/OpSem/QuantumClassical.lean`)

Closed C-mode programs run over configurations $\langle n, \rho, M \rangle$ consisting of a heap size $n \in \mathbb{N}$, an $n$-qubit density matrix $\rho \in \mathcal{M}_{2^n \times 2^n}(K)$, and a runtime term $M$ with de Bruijn variables $x_k$ and heap wire pointers $q < n$:

```text
M, N ::= x_k | q | () | tt | ff | ket(b) | (M ⊗ N) | λA. M | M N
       | let () = M in N | let (x ⊗ y) = M in N | if C then M₁ else M₂
       | meas M | while (x : X). S | gate(k, c)
V, W ::= q | () | b | (V ⊗ W) | λA. M | while (x : X). S | gate(k, c)
E[·] ::= [·] | E N | V E | (E ⊗ N) | (V ⊗ E) | let () = E in N
       | let (x ⊗ y) = E in N | if E then M₁ else M₂ | meas E
```

Transitions $\langle n, \rho, M \rangle \xrightarrow{\ell} \langle n', \rho', M' \rangle$ carry loop-cost labels $\ell \in \{\bullet, \mathsf{loop}, \mathsf{meas}(b)\}$ (`QCLabel`), incrementing loop cost only on `while` unfolding:

$$\frac{\mathsf{IsVal}\;V}{\langle n, \rho, E[(\lambda A.\,M)\,V] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M[V/0]] \rangle} \;(\textsc{E-App}\beta) \qquad \frac{}{\langle n, \rho, E[\mathsf{let}\;() = ()\;\mathsf{in}\;N] \rangle \xrightarrow{\bullet} \langle n, \rho, E[N] \rangle} \;(\textsc{E-LetUnit})$$

$$\frac{\mathsf{IsVal}\;V_1 \quad \mathsf{IsVal}\;V_2}{\langle n, \rho, E[\mathsf{let}\;(x \otimes y) = (V_1 \otimes V_2)\;\mathsf{in}\;N] \rangle \xrightarrow{\bullet} \langle n, \rho, E[N[V_1/0, V_2/1]] \rangle} \;(\textsc{E-LetPair})$$

$$\frac{}{\langle n, \rho, E[\mathsf{if}\;\mathsf{tt}\;\mathsf{then}\;M_1\;\mathsf{else}\;M_2] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M_1] \rangle} \;(\textsc{E-IfTrue}) \qquad \frac{}{\langle n, \rho, E[\mathsf{if}\;\mathsf{ff}\;\mathsf{then}\;M_1\;\mathsf{else}\;M_2] \rangle \xrightarrow{\bullet} \langle n, \rho, E[M_2] \rangle} \;(\textsc{E-IfFalse})$$

$$\frac{\mathsf{IsVal}\;V}{\langle n, \rho, E[\mathsf{while}(x:X.\,S)\,V] \rangle \xrightarrow{\mathsf{loop}} \langle n, \rho, E[\mathsf{let}\;(b \otimes y) = S[V/0]\;\mathsf{in}\;\mathsf{if}\;b\;\mathsf{then}\;(\mathsf{while}(x:X.\,S)\,y)\;\mathsf{else}\;y] \rangle} \;(\textsc{E-While})$$

$$\frac{}{\langle n, \rho, E[\mathsf{ket}(b)] \rangle \xrightarrow{\bullet} \langle n+1, \rho \otimes |b\rangle\langle b|, E[n] \rangle} \;(\textsc{E-Ket})$$

$$\frac{\mathsf{wireList?}\;V = \mathsf{some}\;\vec{q} \quad |\vec{q}| = k \quad \mathsf{ValidWires}(n, \vec{q}) \quad \widehat{U}_{\vec{q}} = \mathsf{liftOnWires}(n, \vec{q}, \llbracket c \rrbracket)}{\langle n, \rho, E[\mathsf{gate}(k, c)\,V] \rangle \xrightarrow{\bullet} \langle n, \widehat{U}_{\vec{q}}\,\rho\,\widehat{U}_{\vec{q}}^\dagger, E[V] \rangle} \;(\textsc{E-Gate})$$

$$\frac{q < n \quad b \in \{\mathsf{ff}, \mathsf{tt}\}}{\langle n, \rho, E[\mathsf{meas}\;q] \rangle \xrightarrow{\mathsf{meas}(b)} \langle n, \Pi_{q=b}\,\rho\,\Pi_{q=b}^\dagger, E[b] \rangle} \;(\textsc{E-Meas}_b)$$

Verified theorems in `QifProof/OpSem/QuantumClassical.lean`: `qc_subject_reduction` (linear wire & type preservation), `qc_decompose_exists` & `qc_decompose_unique` (unique redex decomposition), `qcStep_deterministic` & `qc_progress` (with $\operatorname{Tr}(\rho_0) + \operatorname{Tr}(\rho_1) = \operatorname{Tr}(\rho)$ at measurement), `qc_graded_adequacy`, and `qc_online_clock_adequacy`.

### 6.2 Coherent Controlled-Context Small-Step SOS (`Qif/OpSem/ControlledTerm.lean`)

Extending the `QifUnitary` operational semantics of the QC-QC arXiv paper to higher-order $\lambda_{\mathrm{qif}}$, dilated terms `CTerm N S` reduce over a fixed $N$-qubit register (`Fin N`) and $S$ physical sinks (`Fin S`). A controlled evaluation context $\mathcal{E}_c[\cdot]$ does not enter under $\lambda$ and tracks active enclosing `qif` branch assignments $c \in \mathsf{List}(\mathrm{Fin}\;N \times \mathsf{Bool})$:

```text
M, N ::= x_k | q | () | (M₁ ⊗ M₂) | (M₁ ◁ M₂) | λA. M | M₁ M₂
       | let () = M₁ in M₂ | let (x ⊗ y) = M₁ in M₂ | let (x ◁ y) = M in (K₁ ◁ K₂)
       | await M | assocL M | assocR M | interch M
       | qif C then M₁ else M₀ | (ζ := M₁); M₂ | gate(k, c)
V, W ::= q | () | (V₁ ⊗ V₂) | (V₁ ◁ V₂) | λA. M | gate(k, c)
G    ::= q | () | (G₁ ⊗ G₂) | (G₁ ◁ G₂)              (ground values; value forms (ζ⃗ := q⃗); V)
c    ::= [] | (q, 1) :: c | (q, 0) :: c
E_[] ::= [·]   E_c ::= F[E_c]   E_{(q,1)::c} ::= qif q then E_c else M₀   E_{(q,0)::c} ::= qif q then M₁ else E_c
```

Every local rule $\longrightarrow_c$ lifts under $\mathcal{E}_c[\cdot]$:

$$\frac{\langle R, |\psi\rangle \rangle \longrightarrow_c \langle R', |\psi'\rangle \rangle}{\langle \mathcal{E}_c[R], |\psi\rangle \rangle \longrightarrow \langle \mathcal{E}_c[R'], |\psi'\rangle \rangle} \;(\textsc{C-Ctx}) \qquad \frac{\mathsf{IsCVal}\;V}{\langle (\lambda A.\,M)\,V, |\psi\rangle \rangle \longrightarrow_c \langle M[V/0], |\psi\rangle \rangle} \;(\textsc{C-App}\beta)$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2}{\langle \mathsf{let}\;(x \triangleleft y) = (V_1 \triangleleft V_2)\;\mathsf{in}\;(K_1 \triangleleft K_2), |\psi\rangle \rangle \longrightarrow_c \langle (K_1[V_1/0] \triangleleft K_2[V_2/0]), |\psi\rangle \rangle} \;(\textsc{C-LetSeq})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2}{\langle \mathsf{await}\;(V_1 \triangleleft V_2), |\psi\rangle \rangle \longrightarrow_c \langle (V_1 \otimes V_2), |\psi\rangle \rangle} \;(\textsc{C-Await})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3}{\langle \mathsf{assocL}\;((V_1 \triangleleft V_2) \triangleleft V_3), |\psi\rangle \rangle \longrightarrow_c \langle (V_1 \triangleleft (V_2 \triangleleft V_3)), |\psi\rangle \rangle} \;(\textsc{C-AssocL})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3}{\langle \mathsf{assocR}\;(V_1 \triangleleft (V_2 \triangleleft V_3)), |\psi\rangle \rangle \longrightarrow_c \langle ((V_1 \triangleleft V_2) \triangleleft V_3), |\psi\rangle \rangle} \;(\textsc{C-AssocR})$$

$$\frac{\mathsf{IsCVal}\;V_1, V_2, V_3, V_4}{\langle \mathsf{interch}\;((V_1 \triangleleft V_2) \otimes (V_3 \triangleleft V_4)), |\psi\rangle \rangle \longrightarrow_c \langle ((V_1 \otimes V_3) \triangleleft (V_2 \otimes V_4)), |\psi\rangle \rangle} \;(\textsc{C-Interch})$$

$$\frac{K_1 \neq x_0}{\langle \mathsf{let}\;(x \triangleleft y) = (\mathsf{qif}\;q\;\mathsf{then}\;M_1\;\mathsf{else}\;M_0)\;\mathsf{in}\;(K_1 \triangleleft K_2), |\psi\rangle \rangle \longrightarrow_c \langle \mathsf{let}\;(x' \triangleleft y) = (\mathsf{qif}\;q\;\mathsf{then}\;K_1[M_1/0]\;\mathsf{else}\;K_1[M_0/0])\;\mathsf{in}\;(x' \triangleleft K_2), |\psi\rangle \rangle} \;(\textsc{C-LetSeqQif})$$

$$\frac{F \in \mathsf{UnaryFrame}}{\langle F[(\zeta \coloneqq q);\,M], |\psi\rangle \rangle \longrightarrow_c \langle (\zeta \coloneqq q);\,F[M], |\psi\rangle \rangle} \;(\textsc{C-SinkLift}) \qquad \frac{\zeta_2 < \zeta_1}{\langle (\zeta_1 \coloneqq q_1);\,(\zeta_2 \coloneqq q_2);\,M, |\psi\rangle \rangle \longrightarrow_c \langle (\zeta_2 \coloneqq q_2);\,(\zeta_1 \coloneqq q_1);\,M, |\psi\rangle \rangle} \;(\textsc{C-SinkSwap})$$

$$\frac{\mathsf{wires}(V) = \vec{q} \quad |\vec{q}| = k \quad \vec{q}\text{ distinct} \quad \mathrm{dom}(c) \cap \vec{q} = \emptyset}{\langle \mathsf{gate}(k, \gamma)\,V, |\psi\rangle \rangle \longrightarrow_c \langle V, (C_c\llbracket \gamma \rrbracket_{\vec{q}})|\psi\rangle \rangle} \;(\textsc{C-Gate})$$

$$\frac{M_i = (\vec{\zeta} \coloneqq \vec{a}_i);\,G_i \quad \vec{\zeta}\text{ sorted} \quad \mathsf{sameGroundShape}(G_1, G_0) \quad \vec{w}_i = \vec{a}_i \mathbin{+\!+} \mathrm{wires}(G_i) \quad \vec{w}_0\text{ distinct} \quad \vec{w}_1 \equiv \vec{w}_0 \quad q \notin \vec{w}_0 \quad \mathrm{dom}(c) \cap \vec{w}_0 = \emptyset}{\langle \mathsf{qif}\;q\;\mathsf{then}\;M_1\;\mathsf{else}\;M_0, |\psi\rangle \rangle \longrightarrow_c \langle (\vec{\zeta} \coloneqq \vec{a}_0);\,(G_0 \triangleleft q), (C_{c, q=1}\lceil\sigma\rceil)|\psi\rangle \rangle} \;(\textsc{C-QifMerge})$$

Verified theorems in `QifProof/OpSem/ControlledTerm.lean`: `ctrlStep_preserves_typing`, `ctrlStep_sound`, `ctrlStar_sound`, `stepCtrlTerm?_sound`, `runCtrlTerm_star`, and exact SWITCH verification (`switchOpSem_reaches_nf`, `switchOpSem_choi_eq`, `switchOpSem_plus_eq` yielding $P(+) = 3/4$, and `switchOpSem_agrees_with_compileQ`).

### 6.3 First-Order Side-Output CEK Machine (`Qif/Machine/CEK.lean`)

`Qif/Machine/CEK.lean` defunctionalizes the higher-order stack `Stack : Type 1` into a purely first-order (`Type 0`) CEK machine over side-output values $\mathcal{V}_A(n,e)$ and plans $\mathcal{T}_A(n,e)$ satisfying $n - e = w(A)$:

```text
v ∈ V_A(n,e) ::= unit | bitw | wire_k | ⟨v₁, v₂⟩ | ⟨L | R⟩ | lam(t, ρ) | prim(g) | castv(a, b) | exposed_{h_F}(f) | formal_{A,B}
T ∈ T_A(n,e) ::= ret(v) | pre(P, T) | post(T, P) | keep_k(T) | case(T₀, T₁)
c            ::= eval(t, ρ) | ap(f, v) | bind(T, κ) | invoke(κ, v) | split(T) | read(T)
s            ::= ⟨c | K⟩ | ret(a) | K       (K ::= ε | f :: K, 58 first-order CEKFrame constructors)
```

Representative transitions from the 118-rule relation `CEKStep`:

$$\frac{x = \mathsf{Env.split}\;s\;\rho}{\langle \mathsf{eval}(f\,a, \rho) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{eval}(f, x.\rho_1) \mid \mathsf{appEvalArg}(x, a) :: K \rangle} \;(\textsc{CEK-EvalApp})$$

$$\frac{}{\langle \mathsf{ap}(\mathsf{exposed}_{h_F}(f), v) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{ap}(f, v) \mid \mathsf{apExposedSplit}(h_F, f, v) :: K \rangle} \;(\textsc{CEK-ApExposed})$$

$$\frac{}{\langle \mathsf{invoke}(\mathsf{expose}_{h_F}, v) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \mathsf{ret}(\mathsf{ret}(\mathsf{exposeVal}(h_F, v))) \mid K} \;(\textsc{CEK-InvokeExpose})$$

$$\frac{}{\langle \mathsf{split}(\mathsf{case}(T_0, T_1)) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{split}(T_0) \mid \mathsf{splitCaseL}(T_1) :: K \rangle} \;(\textsc{CEK-SplitCase})$$

$$\frac{}{\mathsf{ret}(L_1, R_1) \mid \mathsf{splitCaseR}(L_0, R_0) :: K \longrightarrow_{\mathrm{CEK}} \mathsf{ret}(\mathsf{case}(L_0, L_1), \mathsf{case}(R_0, R_1)) \mid K} \;(\textsc{CEK-RetSplitCaseR})$$

$$\frac{}{\langle \mathsf{read}(\mathsf{ret}(f)) \mid K \rangle \longrightarrow_{\mathrm{CEK}} \langle \mathsf{ap}(f, \mathsf{quote}_A) \mid \mathsf{readArrowRead}(f) :: K \rangle} \;(\textsc{CEK-ReadArrow}) \qquad \frac{}{\mathsf{ret}(T) \mid \mathsf{rootRead} :: K \longrightarrow_{\mathrm{CEK}} \langle \mathsf{read}(T) \mid K \rangle} \;(\textsc{CEK-RetRootRead})$$

Verified theorems in `QifProof/Machine/CEK.lean`: `step_eq_some_iff`, `cekStep_deterministic`, `cek_progress`, `cmd_runs_to_cek`, `cek_reaches_normalize`, and `cek_terminates_and_agrees` (identical output to `compileQ` and `denoteQ`).

### 6.4 Syntactic Online SWAP-Clock Transition System (`Qif/OpSem/WhileClock.lean`)

The online SWAP-clock system steps directly over compiled loop programs `W : WProgram` and lazily unfolded `ClockList`s:

```text
ι   ::= gate(G^g) | wait_j^g {f?}     (j ≥ 1, f? : Option Frontier)
φ   ::= scan(pc, ρ) | test(ρ) | extend(ρ₀)
S   ::= ⟨r, L, φ⟩ | done(ρ_out)       (ρ ∈ M(posPorts L.nSites ++ qubits L.nQ))
```

The six small-step rules of `OnlineStep` (`QifProof/OpSem/WhileClock.lean`):

$$\frac{U = \mathsf{onlineGateMat}(K, L, G^g)}{\langle r, L, \mathsf{scan}(\mathsf{gate}(G^g) :: pc, \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{scan}(pc, U\rho U^\dagger) \rangle} \;(\textsc{Clk-Gate})$$

$$\frac{1 \le j \le L.\mathsf{nSites} \quad W_j^g = \mathsf{onlineWaitMat}(K, L, j, g)}{\langle r, L, \mathsf{scan}(\mathsf{wait}_j^g\{f?\} :: pc, \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{scan}(pc, W_j^g \rho (W_j^g)^\dagger) \rangle} \;(\textsc{Clk-Wait})$$

$$\frac{}{\langle r, L, \mathsf{scan}([], \rho) \rangle \xrightarrow{\bullet} \langle r, L, \mathsf{test}(\rho) \rangle} \;(\textsc{Clk-ScanEnd}) \qquad \frac{W.\mathsf{root}.n_Q \le L.n_Q}{\langle r, L, \mathsf{test}(\rho) \rangle \xrightarrow{\mathsf{meas}(\mathsf{true})} \mathsf{done}(\mathsf{haltExtract}(W, L, \rho))} \;(\textsc{Clk-TestHalt})$$

$$\frac{}{\langle r, L, \mathsf{test}(\rho) \rangle \xrightarrow{\mathsf{meas}(\mathsf{false})} \langle r, L, \mathsf{extend}(\mathsf{contProject}(L, \rho)) \rangle} \;(\textsc{Clk-TestCont})$$

$$\frac{L' = \mathsf{extend}(W, L) \quad \rho' = \mathsf{embedFresh}(W, L, \rho_0)}{\langle r, L, \mathsf{extend}(\rho_0) \rangle \xrightarrow{\bullet} \langle r + 1, L', \mathsf{scan}(L'.\mathsf{instrs}, \rho') \rangle} \;(\textsc{Clk-Extend})$$

Verified theorems in `QifProof/OpSem/WhileClock.lean`: `onlineInit_wf`, `online_deterministic`, `onlineStep_preserves_wf`, `online_round_reaches_test`, `online_progress` (holding unconditionally even when $\operatorname{Tr}(\rho_{\mathrm{halt}}) = 0$), and `online_unfold_reachable`.

---

## 7. CLI Reference, OpenQASM, Visualizers & Exact Simulator

### `qifc` Flags (`Cli.lean`)

```text
qifc [--dialect new|qcqc|lics] [--no-simplify] [--budget N]
     [--emit ir|flat|qasm3|qasm2|viz|svg|stats|sim] [--input SPEC] [--width N] [--out FILE]
     [--rounds R] [--measure-sites]
     (FILE.qif | --example switch)
```

| Option | Details |
| --- | --- |
| `--dialect D` | `new`, `qcqc`, or `lics`. Overrides any `#dialect` directive in the file (default `new`). |
| `--no-simplify` | Skip the $\beta$/`mux`-push pass (`simplify`). |
| `--budget N` | Maximum AST node count allowed for a rewrite in `simplify` (default `4096`). |
| `--emit TARGET` | `qasm3` (default), `qasm2`, `flat`, `viz`, `svg`, `stats`, `ir`, `sim`. |
| `--input SPEC` | Only with `--emit sim`. Product state of `0`, `1`, `+`, `-` (or Unicode `−`) in big-endian `prog` input wire order (e.g. `"+0"`), or `#k` for computational basis state `k` of the whole program-input register. Defaults to `#0` for `while` programs; when omitted on finite programs, prints the full Choi matrix. |
| `--measure-sites` | Only with `--emit sim` on `while` programs. Also measures the full position register after round 0 to demonstrate interference loss. |
| `--rounds R` | Only for `while` programs. Unfold and execute rounds $0 \dots R$ (default `4`). |
| `--width N` | Only with `--emit viz`. Maximum line width in characters before wrapping into panels (default `100`). |
| `--out FILE` | Write output to `FILE` instead of stdout. |
| `--example switch` | Compile the built-in `examples/switch.qif` program. |

### Wire Roles & OpenQASM 3.0 / 2.0

In a compiled finite circuit (`Qif/Qasm.lean`), the physical register `q` is partitioned into wires ordered as:
- **Inputs:** `Γ♯⁺ ++ α₁ … α_nIn ++ a♯⁻ ++ z₀ … z_{p-1}`
- **Outputs:** `Γ♯⁻ ++ ζ₁ … ζ_nOut ++ a♯⁺`

Every wire carries one of four roles:
1. **`prog`**: Program input/output ports (parameters of `main` use their source names when available, e.g. `c`, `x`; results are `ret` or `ret.0, ret.1, …`). Multi-qubit registers are big-endian.
2. **`alpha`**: Environment inputs prepared in $|1\rangle$ (`reset; x`).
3. **`zeta`**: Environment sinks discarded (traced out) at the end; never measured or checked.
4. **`zero`**: Zero-initialized preparation qubits `z₀, z₁, …` (`reset`) introduced by `inj` / Q-mode kets and consumed by the circuit. There is no ancilla work register to uncompute.

OpenQASM 3.0 (`--emit qasm3`) declares `let prog_in_* = ...;` and `let prog_out_* = ...;` aliases and emits multi-controlled gates directly using `ctrl @` and `negctrl @`. For `while` programs, it declares `qubit[J+1] p;` and `qubit[nQ] q;`, initializes `p[0]` to $|1\rangle$, emits each round guarded by `if (halted == 0) { ... }`, prepares that round's new `α` qubits, sweeps $L_r$, and measures `halt_r = measure p[0];`.

OpenQASM 2.0 (`--emit qasm2`) decomposes controlled gates exactly into `qelib1.inc` (`cx`, `cy`, `cz`, `ch`, `ccx`, `cu1`, `ry`, plus `x` conjugation for negative controls, allocating at most one `anc[0]` for triply controlled $X$). Supported controls: any gate with 0 controls; `x, y, z, h, s, sdg, t, tdg, cx, cz, swap, ccx` with 1 control; `x, y, z, h, s, sdg, t, tdg, cx, cz, swap` with 2 controls; `x, z` with 3 controls. Programs with `while` require `qasm3` (OpenQASM 2.0 lacks mid-circuit measurement and classical control of subsequent rounds).

### Visualizers (`--emit viz` / `--emit svg`)

Both `viz` (Unicode text) and `svg` (standalone SVG with role color-coding and legend) draw one horizontal wire per qubit with input roles on the left and output roles on the right:
- `●` = positive control (`|1⟩`), `○` = negative control (`|0⟩`)
- `⊕` = controlled-$X$ target (uncontrolled $X$ is `[X]`)
- `[H] [Y] [Z] [S] [S†] [T] [T†]` = single-qubit gates
- `×` = SWAP endpoints
- For `while`, `viz` and `svg` emit one panel per round sweep with the position bits `p0 … pJ` on top, marking wait SWAPs and the end-of-round `measure p[0]`.

### Exact Simulation in $\mathbb{Q}(\zeta_8)$

Both the finite simulator (`Qif/Sim.lean`, `Qif/Simulate.lean`) and the clocked `while` simulator (`Qif/While/Sim.lean`) compute exact sparse state vectors over the cyclotomic field:

$$\mathbb{Q}(\zeta_8) = \mathbb{Q}(\sqrt{2}, i) = \{a + b\omega + c\omega^2 + d\omega^3 \mid a, b, c, d \in \mathbb{Q}\}, \qquad \omega = e^{i\pi/4},\ \omega^4 = -1.$$

Because $\sqrt{2} = \omega - \omega^3$ and $i = \omega^2$, every Clifford+T gate (`X, Y, Z, H, S, Sdg, T, Tdg, CX, CZ, SWAP, CCX`) has exact entries in $\mathbb{Q}(\zeta_8)$, eliminating floating-point rounding error completely. All probabilities and density-matrix entries are printed both exactly (in $\mathbb{Q}(\sqrt{2})$ / $\mathbb{Q}(\sqrt{2}, i)$) and as 6-digit decimals.

---

## 8. Formal Verification Guide (`QifProof`)

Every claim about compiler correctness and operational semantics in Qif is proved in Lean 4 inside `QifProof/` and audited at build time.

### Module Structure

| Directory | Contents |
| --- | --- |
| `QifProof/Algebra/`, `QifProof/Linear/` | Algebraic identities, exact `QOmega` ring/positivity proofs, finite-dimensional matrices `Mat K xs ys`, unitary/isometry laws, block permutations |
| `QifProof/Circuit/` | Matrix semantics of `Gate`, `Circuit`, `muxGate`, and flat lowering correctness (`lower_denote`, `lower_run`) |
| `QifProof/Semantics/` | Pure $\lambda_{\mathrm{qif}}$ tensor semantics (`Pure.lean`), assignment algebra (`Asn.lean`), CPM semantics (`CPM.lean`), syntactic dilation adequacy (`cpm_eq_dilate` in `Adequacy.lean`), and `simplify` soundness (`sem_simplify` in `Simplify.lean`) |
| `QifProof/Machine/` | Witness tensors (`Witness.lean`), command specifications (`Spec.lean`), per-rule WP proofs (`SoundEval`, `SoundAp`, `SoundPlan`, `SoundInvoke`), logical-relation termination (`Good.lean`), small-step determinism (`Exec.lean`), first-order CEK correctness (`CEK.lean`), preparation & layout bridges (`PrepSem`, `Bridge`, `LowerOk`), main correctness (`Root.lean`), and gate provenance (`DaggerFree.lean`) |
| `QifProof/OpSem/` | Source quantum-classical SOS (`QuantumClassical.lean`), coherent controlled-context SOS (`ControlledTerm.lean`), and syntactic online SWAP-clock system (`WhileClock.lean`) |
| `QifProof/While/` | Graded loop semantics (`GradedLoop.lean`), SWAP clock algebra (`Clock.lean`), unfolding preservation & earliest arrival (`Unfold.lean`), operational machine & progress (`Progress.lean`), marked dilation & first-order loop-chain adequacy (`Adequacy.lean`), and executable compiler bridge (`Bridge.lean`) |
| `QifProof/Test/` | Kernel-checked tests (`Switch`, `SwitchAdequacy`, `Lower`, `Regression`, `SeqProgress`, `Frontend`, `While`, `WhileClock`) |

### Main Theorems & Proof Boundaries

**Finite programs (`QifProof/Machine/{Root,CEK,DaggerFree}.lean`):**
- **Total & deterministic compilation:** `compileQ_total` proves `compileQ` succeeds on every well-typed `Q`-mode derivation for sufficiently large `fuel`; `compileQ_unique` and `State.step_deterministic` prove the result is unique and fuel-independent; `cek_terminates_and_agrees` establishes the same for the first-order CEK machine (`CEKState.cekStep_deterministic`, `CEKState.cek_progress`).
- **Unconditional semantics preservation:** `compileQ_sem` and `compileQ_denote` prove that for **any** interpretation `[GateInterp K]` of the gate symbols, the compiled circuit (with `z` preparation qubits in $|0\rangle$) equals the pure tensor semantics $\llbracket t \rrbracket_Q$—covering open terms, higher-order cuts, `assocR`, and `expose`.
- **Dagger-freeness (gate provenance):** `compileQ_gates` and `pipeline_gates` prove that every gate symbol in the compiled circuit already occurs in the source `Q`-mode derivation (or dilated/simplified body).
- **End-to-end CPM adequacy:** `pipeline_adequate` and `pipeline_lower_adequate` prove that for every `C`-mode derivation, tracing `ζ` and preparing `α` in $|1\rangle$ and `z` in $|0\rangle$ yields the exact CPM semantics $\llbracket M \rrbracket_{\mathrm{CPM}}$.
- **Simulator soundness:** `Sim.run_spec` and `Sim.apply_eq_denote` prove the sparse $\mathbb{Q}(\zeta_8)$ simulator matches matrix denotation exactly.

**Operational semantics (`QifProof/OpSem/`):**
- **Source QC SOS (`QuantumClassical.lean`):** `qc_subject_reduction`, `qc_decompose_exists`, `qc_decompose_unique`, `qcStep_deterministic`, `qc_progress`, `qc_graded_adequacy`, and `qc_online_clock_adequacy`.
- **Controlled SOS (`ControlledTerm.lean`):** `ctrlStep_preserves_typing`, `ctrlStep_sound`, `ctrlStar_sound`, `stepCtrlTerm?_sound`, `runCtrlTerm_star`, and exact SWITCH agreement (`switchOpSem_reaches_nf`, `switchOpSem_choi_eq`, `switchOpSem_plus_eq`, `switchOpSem_agrees_with_compileQ`).
- **Online SWAP-clock (`WhileClock.lean`):** `onlineInit_wf`, `online_deterministic`, `onlineStep_preserves_wf`, `online_round_reaches_test`, `online_progress`, and `online_unfold_reachable`.

**`while` programs (`QifProof/While/`):**
- **Graded fixpoint & telescoping:** `whileLoop_fixpoint`, `whileLoop_unique`, `telescoping_eq`, `telescoping_le`.
- **SWAP clock & unfolding:** `ctrlGate_unitary`, `waitGate_unitary`, `ClockInstr.applyList_preserves_oneHot`, `ClockInstr.swapClock_recurrence`, `ClockInstr.roundReturned_eq_transferPoly`, `earliest_arrival`, `unfolding_preservation`.
- **Progress & adequacy:** `measurement_completeness`, `while_operational_progress`, `zero_halting_still_progresses`, `marked_dilation_channel`, `returnLe_eq_gradedSum`, `returnInf_leastFixpoint`, plus the direct bridge from `Qif/While/{Template,Clock}.lean` in `Bridge.lean` (`unfold_sites_nodup`, `unfoldToClockInstrs_marked_dilation`, `compileStep_pipeline`, `compileWhile_root_pipeline`).
- **Scope note:** In Lean, graded adequacy $\operatorname{Return}_{\le n}(M) = \sum_{k=0}^n C_{M,k}$ is formalized for first-order constant-step loop chains (`Adequacy.lean`, plus concrete round-8 checks in `Test/WhileClock.lean` and `Test/While.lean`). For the full language with arbitrary nested higher-order coherent control, the general adequacy theorem is proved on paper for the full nested calculus (while Lean formalizes the graded fixpoint, SWAP-clock algebra, unfolding preservation, syntactic operational progress, and constant-step first-order loop-chain adequacy, plus round-8 kernel checks for all four benchmarks).

### The Axiom Audit (`QifProof/Audit.lean`)

Every main theorem and every kernel-checked test is listed in `QifProof/Audit.lean` with `#print axioms` wrapped in `#guard_msgs`. Running `lake build` fails immediately if any proof acquires `sorryAx`, a custom axiom, or `Lean.ofReduceBool` (from `native_decide`). All audited results depend exclusively on Lean's three standard axioms: `propext`, `Classical.choice`, and `Quot.sound` (or a subset thereof).
