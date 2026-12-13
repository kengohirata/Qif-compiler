# Design Note: Higher-Order Quantum Control, Measurement, and `while`

This note explains the core language and compiler design decisions behind **Qif**, connecting the pure higher-order calculus $\lambda_{\mathrm{qif}}$ ([arXiv:2607.15926](https://arxiv.org/abs/2607.15926)) with the measurement, classical control, and measured iteration constructs of the companion QC-QC arXiv paper and research notes ([finite machine](seq-progress.pdf), [measured `while`](while-progress.pdf)).

For hands-on usage and CLI details, see the [English Manual](manual.md) or [Japanese Manual](manual.ja.md); for the module structure and proof inventory, see the [Architecture](architecture-plan.md).

---

## 1. Motivating Examples

### 1.1 The Quantum SWITCH of Measuring Channels

In `examples/switch.qif`, two completely dephasing channels (`Dz` in the $Z$-basis, `Dx` in the $X$-basis) are bound as linear variables in `C`-mode and composed in a coherent superposition of orders inside `embed { ... }`:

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

Three design points make this work:
1. `Dz` and `Dx` have type `Q ⊸ Q`, hiding internal measurements and classical branching behind a `Bool`-free interface.
2. Each `let` instantiation (`let f = Dz`, `let g = Dx`, and `let d = Dz` inside `Dx`) allocates its own fresh measurement environment (`α` input in $|1\rangle$, `ζ` sink traced out).
3. Inside `embed { ... }`, both branches of `qif` refer to the **same** linear variables `f` and `g`, so both execution orders write their measurement records into the same physical sink qubits. On input $|+\rangle \otimes |0\rangle$, the control returns $|+\rangle$ with probability $3/4$.

### 1.2 The Quantum SWITCH of an Unbounded Loop

In `examples/while_switch.qif`, a fair-coin loop `F : Q ⊸ Q` replaces one of the finite channels:

```text
def F : Q ⊸ Q =
  while (x : Q) =>
    if meas (H |0⟩) then (true ⊗ X x) else (false ⊗ x)

def main : Q ⊗ Q ⊸ Q ⊗ Q = λ(c ⊗ x).
  let f = F in
  embed {
    let h ◁ q =
      qif c then (λy. f (Z y)) else (λy. Z (f y))
    in (h x ◁ q)
    |> await
  }
```

Whenever `F` continues for $r$ steps before halting, the two orders differ by a relative phase $(-1)^r$. On $|+\rangle \otimes |0\rangle$, summing over all halting rounds gives $P(+) = \frac{1}{2} + \frac{1}{8} + \frac{1}{32} + \cdots = \frac{2}{3}$. Any execution strategy that measures which branch entered the loop collapses the superposition of wait sites and drops $P(+)$ to $1/2$.

---

## 2. Two-Mode Type System & Dialects

Surface types divide into pure quantum types `P` and general `C`-mode types `A`:

```text
P ::= qreg k | I | P ⊗ P | P ◁ P | P ⊸ P          (Q := qreg 1)
A ::= P | Bool | A ⊗ A | A ⊸ A
```

- **`Q`-mode ($\Delta \vdash_Q M : P$):** Pure $\lambda_{\mathrm{qif}}$ over qubit registers, linear functions, `⊗`, `◁`, `qif`, `await`, `expose`, `assocL`, `assocR`, `interch`, primitive gates, Q-mode kets, and `inj k K : qreg k ⊸ qreg K`. Classical `Bool`, `meas`, `while`, and direct references to global definitions are disallowed.
- **`C`-mode ($\Gamma; \Delta \vdash_C M : A$):** Adds reusable closed globals $\Gamma$, `meas`, `Bool`, classical `if` (with first-order result), `while`, and `embed { ... }` blocks.
- **Mode boundary:** A `C`-mode channel bound to a linear variable whose type is `Bool`-free (`Ty.quantum`) can enter `embed { ... }` freely, regardless of whether its implementation measures or loops. Conversely, to use `qif` or structural `◁` operators inside a `C`-mode function, bind inputs outside and wrap the coherent fragment in `embed { ... }`.

### Dialect Conventions for `qif`

Internal circuits use `mux c arm₀ arm₁ : A ◁ Q`, where `arm₀` runs on control $|0\rangle$ and `arm₁` runs on control $|1\rangle$. Three surface dialects control how `qif c then t else e` maps onto `mux`:

| Dialect | Elaboration | Result type |
| --- | --- | --- |
| `new` (default) | `mux c e t` (`then` = `\|1⟩`) | `A ◁ Q` |
| `lics` | `mux c t e` (`then` = `\|0⟩`) | `A ◁ Q` |
| `qcqc` | `swap (await (mux c e t))` (first-order `A` only) | `Q ⊗ A` |

---

## 3. Dilation Without Clean Ancillas

Syntactic dilation (`Qif/Dilate.lean`) turns a `C`-mode derivation $\Gamma; \Delta \vdash_C M : A$ into a pure `Q`-mode derivation:

$$\Delta^\sharp,\ \vec{\alpha} : Q,\ \vec{\zeta} : (Q \multimap I) \vdash_Q M^\sharp : A^\sharp.$$

Why type environment sinks as $\zeta : Q \multimap I$? Under signed port counting, $(Q \multimap I)^+ = 0$ and $(Q \multimap I)^- = 1$, so every $\zeta$ automatically becomes a physical output wire of the compiled circuit without requiring an explicit discard primitive inside `Q`-mode. Because environment wires are traced out at the end of execution, nothing has to be uncomputed back to $|0\rangle$.

- **`meas`** applies `CX` to `(u ⊗ α)` with $\alpha = |1\rangle$ and routes the complemented copy into a fresh sink $\zeta$, dephasing $u$ in the $Z$-basis.
- **Classical `if`** evaluates `await (mux b♯ arm₀ arm₁)` and sends the control qubit to a fresh sink $\zeta_D$ so no interference survives between arms. Unbalanced `α`/`ζ` counts across branches are matched by routing unused `α`s to sinks and filling spare sinks with $|0\rangle$ (`drain`).
- **Constants & injections:** `C`-mode `bconst`/`ket` consume an `α` input; `Q`-mode `inj k K` and kets consume zero-initialized preparation qubits `z` threaded by `Term.prep`, which become program or sink outputs.

---

## 4. Side-Output Compilation (Why No Adjoint Is Needed)

In $\lambda_{\mathrm{qif}}$, every type has positive ports $a^+$ and negative ports $a^-$, with signed width $w(A) = a^+ - a^-$. Curried functions such as $Q \multimap (Q \multimap Q)$ have $w = -1$. Instead of closing negative ports by applying $U^\dagger$ on borrowed ancillas, the machine in `Qif/Machine/` represents values $\mathcal{V}_A(n, e)$ and plans $\mathcal{T}_A(n, e)$ with explicit **side outputs** $e$ satisfying $n - e = w(A)$:

- **Plan structure:** `Plan` wraps `ret v` with forward prefixes (`pre`), side-output permutations (`post`), direct wire bypasses (`keep k`), and coherent branches (`case T₀ T₁`, which pass the control qubit as the last side output).
- **Splitting (`split`):** Every plan of type $A \triangleleft B$ factors cleanly into $(L : \mathcal{T}_A(n, m),\ R : \mathcal{T}_B(m, e))$ with $m = n - w(A) = e + w(B) \ge 0$, commuting directly through `case` branches. As a result, `assocL`, `assocR`, and `expose` compile unconditionally at any position in a term.
- **Open terms:** `Val.quote` turns free variables (including higher-order ones and `Q ⊸ I` sinks) into values with negative ports on their side outputs; `read` turns any `Plan` into a forward `Circ` instruction list.

The optional `simplify` pass (`Qif/Simplify.lean`) pushes `app` inside `mux` (`let h ◁ q = mux c t e in (h x ◁ q) ↦ mux c (t x) (e x)`) and runs linear $\beta$-reduction before compilation. Both the simplified and unsimplified paths are unconditionally verified and produce the exact same channel on `examples/switch.qif` (8 qubits, 18 gates).

---

## 5. Measured `while` & Coherent Wait Sites

To keep unbounded iteration coherent across quantum branches without uncomputation, Qif separates **template compilation** from **clocked unfolding**:

1. **Graded cost & templates:** Counting every loop body entry with $u$, a loop $\mathsf{while}(x.\,S)$ with exit map $B$ and step map $D$ satisfies $W(u) = u B(u) + u W(u) D(u)$. Compiling the one-step body `λx. let (b, y) = S[x] in if b then next(y) else y` leaves recursive/nested calls as opaque `Gate.call` slots.
2. **Logical calls vs. wait sites:** Each bound loop instance gets a **logical call address** owning one measurement environment block per unfolding round (shared across `qif` branches), while each syntactic call site $j \ge 1$ gets its own **wait bit** $p_j$ in a one-hot register $(p_0, p_1, \dots, p_J)$.
3. **The SWAP clock:** During each round's sweep over $L_r$, ordinary gates are guarded by `p₀ = 1 ∧ g`, while each wait $\mathsf{wait}_j^g$ emits $\mathrm{SWAP}(p_0, p_j)$ guarded by `g` **without** checking `p₀ = 1`. That single controlled SWAP parks an incoming running branch at $p_j$ and simultaneously resumes any branch waiting at $p_j$ from the previous round.
4. **Single-bit halting test & lazy expansion:** At the end of round $r$, only `p₀` is measured (`halt_r = measure p[0]`). On `0`, waiting superpositions stay untouched, one more layer of templates is attached at the frontier, and round $r+1$ begins.

---

## 6. Independent Cross-Checks

Two Python scripts in `python/` provide independent verification of the benchmark numbers:
- `python/check_while_clock.py` (standard library only): computes exact amplitudes in $\mathbb{Q}(\sqrt{2})$ through round 8 for all four `while` benchmarks (`switch`, `two`, `nested`, `mixed`) and checks unfolding invariance, polynomial transfer, trace conservation, and wait-site measurement interference.
- `python/qcqc_bridge.py` (requires NumPy): compares a hand-dilated NumPy simulation of `examples/switch.qif` against Kraus matrices ($P(+) = 3/4$ coherently vs. $1/2$ when environment wires are swapped by execution order).

| Benchmark | Halted through round 8 | Pending after round 8 | $P(+)$ through round 8 | Limit |
| --- | ---: | ---: | ---: | ---: |
| `while_switch` (coin + $X$ loop with $Z$) | $255/256$ | $1/256$ | $85/128$ | $2/3$ |
| `while_switch` (`--measure-sites` after round 0) | $255/256$ | $1/256$ | $255/512$ | $1/2$ |
| `while_two` (two loops under SWITCH) | $247/256$ | $9/256$ | $55/64$ | $8/9$ |
| `while_nested` (nested loops) | $201/256$ | $55/256$ | — | — |
