# A Compiler Combining Higher-Order Quantum Control, Measurement and `while`

Design note v2 | Targets Hirata–Tsukada, [arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1), and the QC-QC arXiv paper *A Physically-Realisable Quantum Programming Language with Quantum-Controlled Quantum Channels*, extended with a measured `while` loop.

> This note records the design decisions behind Qif. The Lean implementation follows it; the
> authoritative descriptions of what was actually built are the [English manual](manual.md), the
> [Japanese manual](manual.ja.md), the [architecture plan](architecture-plan.md) and the two
> research notes ([finite machine](seq-progress.tex), [measured `while`](while-progress.tex)).
>
> Version 2 of the design makes two changes to the back end. First, the finite compiler is the
> **dagger-free side-output machine**: a value may owe wires to its context as explicit side
> outputs, so pending negative ports are never closed by building an inverse circuit, and there
> is no work register. Second, C-mode has a **measured `while`** compiled to finite loop
> templates and executed by a coherent **SWAP clock**, one measured round at a time.

## 1 The first programs to run

### 1.1 The quantum SWITCH of two measuring channels

Two channels containing measurements are bound outside, and a quantum conditional returns a
function expressing *in which order to use them*. The argument is supplied first, and only then
is the control bit extracted. `embed` marks the embedding of Q into C explicitly.

~~~text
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
~~~

Here `|> await` acts on the whole let-seq. The inputs are ordered control, target; the outputs
are ordered target, control. `Dz` is complete dephasing in the Z basis and `Dx` is complete
dephasing in the X basis. The variables `f` and `g` denote channels, yet both have type `Q ⊸ Q`.
`main` instantiates `f` and `g` exactly once each; the `Dz` inside `Dx` is a different instance
from `f`. What matters is that the two branches use the *same* linear bindings. On
`|+⟩ ⊗ |0⟩`, the control is found in `|+⟩` with probability 3/4.

### 1.2 The SWITCH of an unbounded loop

The second program places a loop that runs for a random, unbounded number of rounds under the
same kind of coherent control.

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

Each round of `F` tosses a fair coin: `true` applies `X` and continues, `false` exits with the
state. The two orders differ by a sign `(−1)^{r−1}` on the runs that exit after `r` body
entries. On `|+⟩ ⊗ |0⟩`, the probability of `+` on the control is the series
`1/2 + 1/8 + 1/32 + … = 2/3`. A compiler that records *where* each branch is waiting (instead of
keeping that information coherent) gets 1/2.

## 2 Surface language and type checking

The surface language has two checking modes. The subscripts Q and C on judgements denote the
mode.

~~~text
P ::= qreg k | I | P ⊗ P | P ◁ P | P ⊸ P          (Q := qreg 1)
A ::= P | Bool | A ⊗ A | A ⊸ A
FO(A)  =  no ⊸ occurs in A
~~~

`qreg k` is a register of `k` qubits. Every wire of the compiled circuit is a qubit.

- **Q mode.** `Δ ⊢Q M : P`. The pure language of the LICS paper is available: λ, application,
  `⊗`, `◁`, `let h ◁ q`, `qif`, `await`, `expose`, `assocL`, `assocR`, `interch`, gates, kets and
  the register injection `inj n N : qreg n ⊸ qreg N` (zero extension by `N − n` fresh `|0⟩`
  qubits). Measurements, `Bool`, `while` and direct references to global definitions are
  excluded.
- **C mode.** `Γ ; Δ ⊢C M : A`. `Γ` holds reusable closed definitions and `Δ` is linear.
  Measurement, classical `if`, `while`, instantiation of globals and embedding of Q terms are
  allowed. The result of a classical `if` stays first-order.
- **Connecting the modes.** A value obtained in C is bound to a linear variable; if its type is a
  `P` (no `Bool` occurs), it can be used in Q. The implementation of a bound channel is *not*
  required to be unitary: it may measure, and it may loop. To use a structural rule of Q from C,
  bind the value to a variable first and then embed.
- **Out of scope.** `seq` types containing `Bool` in general, general recursion, abort, and
  one-shot queries to unknown devices are left as separate extensions. None of them is needed to
  accommodate the pure language, the terminating base language of the arXiv paper, and the
  measured `while`.

The quantum branching rule is a single rule:

$$
\frac{\Delta_0\vdash_Q c:Q\qquad
      \Delta_1\vdash_Q t:P\qquad
      \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft Q}
$$

The side condition is that `Δ₀` and `Δ₁` are disjoint. Agreement of the branches' resources is
checked by the unique binding IDs and types of the variables, independently of the order in which
they occur in the syntax. The separation of the left and right binders of let-seq, and
first-orderness of the left component of `await` and of the tail of `expose`, are also checked
at this stage. `await (qif c then X else I)` is an error because its left component is a
function.

The loop rule is a C-mode rule with a first-order state:

$$
\frac{\Gamma;\;x:X\vdash_C S:\mathsf{Bool}\otimes X\qquad X\ \text{first-order}}
     {\Gamma;\;\emptyset\vdash_C \mathsf{while}(x.S):X\multimap X}
$$

The body is closed except for the state variable (and globals): linear variables of the enclosing
scope cannot be captured (persistent linear data must travel through the state). The flag `false`
exits with the state, `true` runs the body again. A `while` is rejected inside `embed`; bind the
loop outside, as in §1.2.

**Differences in convention between the two papers.** The internal representation is
`Mux(c, arm0, arm1) : P ◁ Q`. In the new language, `then` is `|1⟩`, following the arXiv paper.
In the LICS-compatible parser, `then` is `|0⟩`. The convention applied when porting is decided
by the input dialect, never inferred from types.

| Input | Elaboration |
|---|---|
| LICS `qif c then t else e` | `Mux(c, t, e)` |
| new-language `qif c then t else e` | `Mux(c, e, t)` |
| QC-QC (arXiv paper) first-order `qif c then t else e` | `swap(await(Mux(c, e, t)))` |

The final swap restores the arXiv paper's `Q ⊗ P`. A general `P ◁ Q → P ⊗ Q` is never derived
implicitly from the LICS rules.

## 3 Intermediate representation and transformations

| Stage | Product | Invariant maintained |
|---|---|---|
| Name resolution, type checking | Derivation tree carrying modes, types, binding IDs and linear usage sets | Branches match the same resources; other parallel premises are disjoint |
| Syntactic dilation | Open term of pure λ_qif plus a table of auxiliary ports | Measurements, classical values and globals are translated; output environments are named |
| Local simplification | Pure derivation tree with the same boundary | Same port IDs and amplitudes are preserved. Optional |
| Preparation | Injection-free, balanced derivation over `p = w(A) − w(Γ)` fresh zero qubits | `w(Γ) = w(A)` in every subterm |
| Normalisation | Values and plans with side outputs on a deterministic stack machine | `n − e = w(A)` for every value of type `A` with `n` inputs and `e` side outputs |
| Read-back | Forward instruction list `Circ k` | Every gate is a gate symbol of the source; no adjoint |
| Boundary handling | Preparation of `α` and `z`, gate sequence, read-out and environment discard | `Γ⁺ A⁻ Z → Γ⁻ A⁺` up to the order of wires |
| Loop templates (`while` only) | One compiled template per loop body, with call slots | Each logical call owns one environment register; each call site owns one wait bit |
| Clock program (`while` only) | Rounds of guarded gates, wait SWAPs and one `p₀` measurement | One-hot position register; frontier extended by one layer per round |

### 3.1 Key points of the connection

`A♯` is the type with `Bool` replaced by `Q`. After instantiating globals, the following open
term is generated for the arXiv paper's auxiliary inputs `α` and auxiliary outputs `ζ`:

$$
\Delta^\sharp,\;\vec\alpha:Q,\;\vec\zeta:(Q\multimap I)
   \vdash_Q M^\sharp:A^\sharp .
$$

Each `ζ` is a free variable reserved for the compiler. `(ζ := L); N` unfolds to
`let _ = ζ L in N`. A quantum port of type `Q ⊸ I` has no positive wires and exactly one negative
wire. Therefore the `ζ`'s in the context become physical output wires, and no discard needs to be
inserted in the middle of a pure circuit. The boundary of the compiled circuit is

$$
(\Delta^\sharp)^+\otimes (A^\sharp)^-\otimes H_\alpha\otimes H_z
  \longrightarrow
(\Delta^\sharp)^-\otimes (A^\sharp)^+\otimes H_\zeta ,
$$

up to reordering of wires, where `H_z` is the register of preparation qubits. The implementation
distinguishes four kinds of wires.

| Wire | Input side | Output side |
|---|---|---|
| Program (`prog`) | Supplied by the caller | Ports of the return value and of external arguments |
| Environment input (`alpha`) | The arXiv paper's `α`, prepared in `|1⟩` | Becomes a program or sink wire |
| Environment sink (`zeta`) | — | May be entangled with the input; partially traced at the end, never measured |
| Preparation (`zero`) | `z₀, z₁, …`, prepared in `|0⟩` for injections and constant kets | Consumed: becomes a program or sink wire |

There is no work register: nothing has to be returned to `|0⟩`, so there is no cleanliness check
at the end of the circuit. The preparation qubits are inputs of the circuit like any other; the
correctness theorem holds when they start in `|0⟩`. A program that contains `while` adds the
position register `p` (§6).

### 3.2 Handling of each construct

1. **meas.** Apply CX to the input and a fresh `α`, use the original wire as the representation
   of the `Bool`, and send the copy to `ζ`. Since `α` is `|1⟩`, the record is the complement of
   the input. Discarding the record dephases in the Z basis.
2. **global.** A closed definition is compiled into a template. Each instantiation `let f = F`
   gets fresh auxiliary ports. In `let f = F in let g = F`, `f` and `g` are distinct resources.
   The same `f` in both branches of a `qif` is one and the same resource. Substitutions after
   instantiation never renumber ports.
3. **qif.** The Q derivation tree is preserved. No new C measurement is generated inside.
   Channels and auxiliary ports that are already bound are matched across branches; even when
   arguments have the same type, the matching must never be permuted arbitrarily.
4. **classical if.** Translate into a `Mux` controlled by the representation of the `Bool`, await
   the first-order result, and send the control wire to a fresh `ζ`. The two branches are padded
   to the same auxiliary ports: unused `α`'s of one side are routed to dedicated outputs, and
   missing outputs are filled with constant states generated from `I ≅ 1` and `inj`. Since the
   control wire is discarded, no interference between the branches remains. This adjustment is
   **not** used for the quantum `qif`.
5. **Bool boundary.** Classical inputs are embedded as diagonal states in the computational
   basis, and only classical outputs are read out in that basis. Ordinary quantum outputs are
   kept.
6. **inj and kets.** The preparation pass replaces every register injection, including the
   constant kets `|0⟩`, `|1⟩` of Q-mode, by a closure over fresh zero-initialised variables, so
   that every subterm becomes balanced (`w(Γ) = w(A)`). After the pass the derivation contains no
   injection, and the machine works with balanced terms only.
7. **while.** The loop body is compiled once into a template with a call slot for the next
   iteration (§6). The template is an ordinary finite derivation and goes through every stage
   above; only its call slots are left for the clock program.

## 4 The dagger-free side-output machine

### 4.1 Widths and side outputs

Every type has signed ports: `(A ⊗ B)^± = A^± B^±`, `(A ◁ B)^± = A^± B^±` and
`(A ⊸ B)^± = A^∓ B^±`. The **width** of a type is `w(A) = a⁺ − a⁻`, the number of positive
qubits minus the number of negative ones. For example `w(Q ⊸ Q) = 0` and
`w(Q ⊸ (Q ⊸ Q)) = −1`.

A machine value `V_A(n, e)` of type `A` has `n` input wires and owes `e` **side outputs** to its
context, with

$$
n = w(A) + e, \qquad\text{equivalently}\qquad n - e = w(A).
$$

A negative-width function is therefore not an error to be repaired by uncomputation: it is a
value whose surplus negative ports leave as side outputs, in order. A computation plan
`T_A(n, e)` has the same balance and is built from five constructors: `ret` (return a value),
`pre` (run a gate before), `post` (run a gate after), `keep_k` (pass `k` wires through) and
`case` (branch on the last input, which is passed to the last side output). The control of a
`qif` thus travels as an ordinary wire until it is released.

### 4.2 The structural operations

- **bind.** A plan is sequenced with a continuation linearly; `case` commutes with `bind`
  branchwise.
- **split.** Every plan of a sequential type `A ◁ B` splits into a plan for `A` followed by a
  plan for `B`, with the middle width `m = n − w(A) = e + w(B) ≥ 0`. Splitting commutes with
  `case`: `case(L₀, L₁) ⋆ case(R₀, R₁) = case(L₀ ⋆ R₀, L₁ ⋆ R₁)`. Because `split` always
  succeeds, `assocL`, `assocR` and `expose` need no context restriction.
- **quote and read.** `quote_A` turns a value into a plan and `read_A` turns a plan into a
  forward circuit on `n + a⁻ → a⁺ + e` wires. A sink `Q ⊸ I` quotes to a plan with zero inputs
  and one side output.
- **Sequence introduction, letSeq, await, expose, choice.** Each is a short plan identity over
  `keep`, `case` and `split`; `expose` returns a value `h_f : V_{X⊸A}(n, e + b)` that carries the
  first-order tail as extra side outputs.

### 4.3 The stack machine

The rules are six commands: `eval`, `ap` (apply), `bind`, `invoke`, `split` and `read` (`quote` is
a pure function). A deterministic stack machine runs them with frames that remember the client
waiting for each reply. The top-level program is

~~~text
normalize t := call (eval t.prep _ (Env.quote (Γ ++ t.zctx))) (fun T => call (read T) ret)
~~~

The machine is total on well-typed derivations (a logical relation on values), sound (every rule
meets its witness-tensor specification), deterministic, and gate-preserving: every gate of the
result is a gate symbol of the source. These are Lean theorems for every derivation, with no
hypothesis on the shape of its cuts.

## 5 Fixed strategy and optimisation

The reference implementation is a left-to-right traversal of the typing derivation. A `Mux` is
visited in the order control, arm 0, arm 1. A cut composes positive wires ordinarily and routes
negative wires as side outputs in a fixed order. No measurement or trace remains in the pure
derivation that the machine normalises: measurements live in the environment wires introduced by
dilation.

The following rewrite is tried first, on the typed pure intermediate representation.

~~~text
let h ◁ q = Mux(c,t,e) in (h x ◁ q)
    → Mux(c, t x, e x)
~~~

The conditions are: the resources of `x` are disjoint from those of `c`, `t`, `e`; `q` is
returned unchanged; and the two `x`'s use the same resources. Restricting both sides to the block
of each control basis state yields the same application, so the linear maps agree on
superpositions as well. Then values are substituted and β-reduced. Instantiation of inputs and
numbering of auxiliary ports have already been completed at this point.

Optimisation is a single left-to-right pass; the same pass is not reapplied recursively to
subtrees it generated. If a size budget is exceeded, the original tree is restored and processed
by an ordinary cut. Hence progress never depends on whether the optimisation succeeds. A rewrite
that is equivalent as a standalone channel must, to be performed inside a pure branch, also
preserve relative phases and the correspondence of environments.

## 6 The measured `while` and the SWAP clock

### 6.1 Semantics and cost

With a body `S` that splits into the exit part `B` and the continue part `D`, the loop denotes
the least fixpoint

$$
\mu L.\,(B + L\circ D) = \sum_{r\ge 0} B\circ D^{r}.
$$

The compiler needs a *graded* version that counts rounds. Every body entry costs one round
(including the entry that exits, and the entries of nested loops), so the round-graded loop
`W(u) = Σ_k W_k u^k` solves

$$
W(u) = u\,B(u) + u\,W(u)\,D(u),
\qquad W_0 = 0,\quad W_{k+1} = B_k + \sum_{i+j=k} W_i\,D_j .
$$

A loop-free return is visible in round 0, a single loop that exits at once in round 1, and two
consecutive loops that both exit at once in round 2.

### 6.2 Templates, logical calls and call sites

Each loop body becomes a template

~~~text
λx. let (b, y) = S[x] in cif b then call_next(y) else y
~~~

compiled once by the finite machine with `call_next` left as a slot (`Gate.call`). Two different
identifiers are attached to every call:

| Identifier | Owns | Shared between the arms of a `qif`? |
|---|---|---|
| Logical call `a` | The environment register of that call (its `α` and `ζ` wires) | Yes: the same channel instance writes the same record in both arms |
| Call site `j` | The wait bit `p_j` | No: every syntactic site has its own bit |

The logical call is what makes the two orders of §1.2 interfere (exactly as the environment IDs of
§3.2 do for the finite SWITCH). The site is what tells the clock where a branch is parked.

### 6.3 The clock

The position register is one-hot: `p₀ = 1` means "running", `p_j = 1` means "waiting at site
`j`". Every round is one sweep over the current unfolding:

| Instruction | Applied when | Effect |
|---|---|---|
| Gate `G` under guard `g` | `p₀ = 1 ∧ g` | Runs the gate on the running amplitude only |
| `wait_j^g` | `g` only (deliberately **no** `p₀ = 1` condition) | `SWAP(p₀, p_j)`, three controlled bit flips |

Omitting the `p₀` condition is the point of the construction. The SWAP moves a running amplitude
into site `j` *and* moves the amplitude that was already waiting at site `j` back into the running
position, in the same unitary. One-hotness is preserved, the parked amplitude is never touched by
any other instruction, and no executed prefix is ever reversed.

At the end of the sweep **only `p₀` is measured**:

- outcome `1`: the run has returned; the data wires are the output, and the position and
  environment registers are discarded;
- outcome `0`: the pending state is kept exactly as it is, one more layer of templates is
  attached at the frontier of the unfolding (lazy one-layer unfolding), and the next round starts.

The wait sites themselves are never measured. Measuring them would reveal which order a branch
is in, and in §1.2 that drops the probability from `2/3` to `1/2`.

### 6.4 Why the rounds are correct

Per wait, the amplitude obeys `a_i(r) = (I − P) a_{i−1}(r) + P a_{i−1}(r − 1)`: the part selected
by the guard is delayed by one round. Collecting the delays as a polynomial
`D_g(z) = (I − P_g) + z P_g` gives the transfer identity `a(r) = [z^r] U_L(z) v`: the amplitude
returned in round `r` is the `z^r` coefficient of the unfolded program. A call at depth `d` is
reached no earlier than round `d`, so extending the unfolding by one layer does not change any
earlier round. With the environment traced out, the doubled round-`r` coefficient is the graded
channel `C_{M,r}` (marked dilation lemma), and the returned output after `n` rounds is
`Return≤n = Σ_{k≤n} C_{M,k}`, which increases to the CPM semantics.

## 7 Verification and the split of proofs

**Finite programs.** For every well-typed derivation the compiler terminates, its result does not
depend on the step budget, the compiled circuit denotes the pure semantics `⟦t⟧_Q` when the
preparation qubits start in `|0⟩`, and the CPM semantics of every C-mode program is the traced,
`|1⟩`-prepared reading of the compiled dilation:

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   [V(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha\otimes|0\cdots0\rangle\langle0\cdots0|_z)V^\dagger]\right).
$$

`s` and `r` are the encoding and read-out of `Bool`, and `V` is the unitary of the forward
circuit. The proof goes through witness tensors for each machine rule (soundness), a logical
relation for normalisation (totality), and determinism of the stack machine; it holds for an
arbitrary interpretation of the gate symbols. Flat lowering, simplification, dilation and the
exact simulator are proved separately.

**`while`.** The graded loop equation and its uniqueness, the one-hot clock algebra, the wait
recurrence and the transfer identity, the lazy-unfolding preservation theorem, measurement
completeness, operational progress (also in rounds with zero halting probability), the marked
dilation lemma, and the site-distinctness and pipeline bridge (`QifProof/While/Bridge.lean`) are
proved in Lean. The graded adequacy `Return≤n = Σ_{k≤n} C_{M,k}` is proved in Lean for
first-order constant-step loop chains and on paper for the whole language. Four benchmarks (the
SWITCH of a loop, two loops in sequence under a SWITCH, nested loops, and a partially divergent
loop) are checked exactly in the Lean kernel through round 8 (`CheckWhileClock.lean`), and the
surface-to-clock pipeline on `examples/while_*.qif` and `examples/bad/while_*.qif` is checked in
`QifProof/Test/While.lean`.

**QC-QC external slots.** Circuit generation is for a *known* implementation: every gate of the
result is a forward gate of the source program. The property that an external channel is called
exactly once per history does not follow from this. On a path that preserves external slots,
first recognise the scope of the arXiv paper's existing theorems; anything else is left undecided
until a separate proof is obtained that preserves the number of calls while eliminating
higher-order cuts.

## 8 Measurements and implementation order

### 8.1 The finite SWITCH cross-check

The accompanying `python/qcqc_bridge.py` is a hand dilation of the opening example. For `Dz` and
`Dx` it uses a one-environment-bit implementation combining measurement and re-preparation. Run
`python3 python/qcqc_bridge.py` from the repository root with Python 3.10 or later and NumPy. It
uses the earlier NumPy prototype `python/qif_machine.py`; the Python code has no parser, no
general dilation and no automatic optimisation, and it is not part of the trusted path.

The reference value is built independently from Kraus operators `Fᵢ`, `Gⱼ`. Reordering the
outputs to control, target gives

$$
K_{ij}=|0\rangle\langle0|\otimes F_iG_j+
       |1\rangle\langle1|\otimes G_jF_i .
$$

The input is `|+⟩ ⊗ |0⟩` and the control is read in the X basis. The Choi error is the maximum,
over matrix entries, of the absolute difference from the expected channel.

| Case | Negative cut ports | Records incl. permutations | Choi error | P(+) |
|---|---:|---:|---:|---:|
| Composed while still higher-order | 3 | 934 | 1.22 × 10⁻¹⁵ | 0.75 |
| Rewrite above applied by hand | 0 | 44 | 2.47 × 10⁻³² | 0.75 |
| Environment basis of the same channel changed in both branches simultaneously | 3 | — | 2.66 × 10⁻¹⁵ | 0.75 |
| Environment deliberately swapped by execution order in one branch only | — | — | 0.25 | 0.50 |

Record counts are the numbers of circuit records in the prototype, not counts of two-qubit gates
on hardware. The last case is still trace preserving, so a normalisation check alone cannot
detect the error. The Lean compiler reproduces the first two values exactly
(`Qif.Examples.SwitchTest.simp_plus`, `…simp_swapped`, `…raw_plus`, `…raw_swapped`), and both
pipelines lower to 8 qubits and 18 gates.

### 8.2 The `while` cross-check

`python/check_while_clock.py` simulates the SWAP clock exactly in `ℚ(√2)` (standard library
only) for the four benchmarks, rounds 0 to 8. In every round it also checks that the lazily
extended program agrees with the fully unfolded one, that the returned amplitude is the
`z^r` coefficient of the unfolded polynomial, and that returned plus pending mass is 1. Its
values agree with the kernel checks (the measured-wait row is a kernel check and `qifc
--measure-sites` / `smoke` check):

| Benchmark | Halted through round 8 | Pending after round 8 | `P(+)` through round 8 | Limit |
|---|---:|---:|---:|---:|
| SWITCH of a coin + `X` loop with `Z` | 255/256 | 1/256 | 85/128 | 2/3 |
| Same, wait site measured after round 0 | — | — | 255/512 | 1/2 |
| Two loops under a SWITCH | 247/256 | 9/256 | 55/64 | 8/9 |
| Nested loops | 201/256 | 55/256 | — | — |
| Partially divergent loop | 1/2 | 1/2 | — | — |

### 8.3 Implementation units

| Unit | Python prototype | Lean |
|---|---|---|
| Annotated AST, binding IDs, Q/C modes, linear usage sets, dialects, `while` | `surface.py`, `check.py` (planned) | `Qif/Frontend/` |
| `meas`, `Bool`, classical `if`, globals and environment IDs | `dilate.py`, `ports.py` (planned) | `Qif/Dilate.lean` |
| Pushing applications inward, β-reduction | `simplify.py` (planned) | `Qif/Simplify.lean` |
| Preparation, side-output machine, read-back | `qif_machine.py` (earlier strategy) | `Qif/Machine/` |
| Output of qubit circuits | `emit.py` (planned) | `Qif/Circuit/Lower.lean`, `Qif/Qasm.lean`, `Qif/Viz.lean` |
| Loop templates and the SWAP clock | `check_while_clock.py` (exact checks) | `Qif/While/` |
| Proofs | — | `QifProof/` |
