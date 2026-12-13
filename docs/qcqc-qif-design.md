# A Compiler Combining Higher-Order Quantum Control and Measurement

Design draft v0.1 | Targets Hirata–Tsukada, [arXiv:2607.15926v1](https://arxiv.org/abs/2607.15926v1), and the QC-QC arXiv paper *A Physically-Realisable Quantum Programming Language with Quantum-Controlled Quantum Channels*.

> This is the original design note. The Lean implementation follows it closely; the
> authoritative descriptions of what was actually built are the
> [English manual](manual.md) and the [architecture plan](architecture-plan.md).

## 1 The first program to run

Two channels containing measurements are bound outside, and a quantum conditional returns a function expressing *in which order to use them*. The argument is supplied first, and only then is the control bit extracted. Below is the proposed surface syntax; `embed` marks the embedding of Q into C explicitly.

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

Here `|> await` acts on the whole let-seq. The inputs are ordered control, target; the outputs are ordered target, control. Dz is complete dephasing in the Z basis and Dx is complete dephasing in the X basis. The variables f and g denote channels, yet both have type `Q ⊸ Q`. `main` instantiates f and g exactly once each; the Dz inside Dx is a different instance from f. What matters is that the two branches use the *same* linear bindings.

## 2 Surface language and type checking

The first version adopts a scope in which the embeddings of the two languages can be tested separately. The subscripts Q and C on judgements denote the checking mode.

~~~text
P ::= d | I | P ⊗ P | P ◁ P | P ⊸ P
A ::= P | Bool | A ⊗ A | A ⊸ A
Q ::= 2
FO(A)  =  no ⊸ occurs in A
~~~

- **Q mode.** `Δ ⊢Q M : P`. The pure language of the LICS paper is available. Measurements, Bool and direct references to global definitions are excluded. The LICS `inj` is kept as a pure embedding.
- **C mode.** `Γ ; Δ ⊢C M : A`. Γ holds reusable closed definitions and Δ is linear. Measurement, classical `if`, instantiation of globals and embedding of Q terms are allowed. The result of a classical `if` stays first-order.
- **Connecting the modes.** A value obtained in C is bound to a linear variable; if its type is a P, it can be used in Q. (Being a P means that no Bool occurs.) The implementation of a bound channel is *not* required to be unitary. To use a structural rule of Q from C, likewise bind the value to a variable first and then embed.
- **Scope of the first version.** seq types containing Bool in general, recursion, abort, and one-shot queries to unknown devices are left as separate extensions. None of them is needed to accommodate both the original pure language and the terminating base language of the arXiv paper.

The quantum branching rule is unified into the following single rule.

$$
\frac{\Delta_0\vdash_Q c:2\qquad
      \Delta_1\vdash_Q t:P\qquad
      \Delta_1\vdash_Q e:P}
     {\Delta_0,\Delta_1\vdash_Q\mathsf{qif}(c,t,e):P\triangleleft 2}
$$

The side condition is that Δ₀ and Δ₁ are disjoint. Agreement of the branches' resources is checked by the unique binding IDs and types of the variables, independently of the order in which they occur in the syntax. The separation of the left and right binders of let-seq, and first-orderness of the left component of `await` and of the tail of `expose`, are also checked at this stage. `await (qif c then X else I)` is an error because its left component is a function.

**Differences in convention between the two papers.** The internal representation is `Mux(c, arm0, arm1) : P ◁ 2`. In the new language, `then` is 1, following the arXiv paper. In the LICS-compatible parser, `then` is 0. The implicit conversion applied when porting is decided by the input dialect, never inferred from types.

| Input | Elaboration |
|---|---|
| LICS `qif c then t else e` | Mux(c,t,e) |
| new-language `qif c then t else e` | Mux(c,e,t) |
| QC-QC (arXiv paper) first-order `qif c then t else e` | swap(await(Mux(c,e,t))) |

The final swap restores the arXiv paper's `2 ⊗ P`. A general `P ◁ 2 → P ⊗ 2` is never derived implicitly from the LICS rules.

## 3 Intermediate representation and transformations

| Stage | Product | Invariant maintained |
|---|---|---|
| Name resolution, type checking | Derivation tree carrying modes, types, binding IDs and linear usage sets | Branches match the same resources; other parallel premises are disjoint |
| Syntactic dilation | Open term of pure λqif plus a table of auxiliary ports | Measurements, classical values and globals are translated; output environments are named |
| Local simplification | Pure derivation tree with the same boundary | Same port IDs and amplitudes are preserved. Optional |
| Circuit generation | Typed reversible circuit, internally a DAG with sharing | At each cut, positive wires are connected first and negative wires are closed in leaf order |
| Boundary handling | Input preparation, gate sequence, output read-out and environment discard | Any remaining ordinary function arguments are returned as an unlinked module |

### Key points of the connection

`A♯` is the type with Bool replaced by 2. After instantiating globals, the following open term is generated for the arXiv paper's auxiliary inputs α and auxiliary outputs ζ.

$$
\Delta^\sharp,\;\vec\alpha:2,\;\vec\zeta:(2\multimap I)
   \vdash_Q M^\sharp:A^\sharp .
$$

Each ζ is a free variable reserved for the compiler. `(ζ := L); N` unfolds to `let _ = ζ L in N`. A quantum port of type `2 ⊸ I` has no positive wires and exactly one negative wire. Therefore, when the earlier machine is used unchanged, the ζ's in the context become physical output wires, and no discard needs to be inserted in the middle of a pure circuit.

$$
(\Delta^\sharp)^+\otimes (A^\sharp)^-\otimes H_\alpha
  \longrightarrow
(\Delta^\sharp)^-\otimes (A^\sharp)^+\otimes H_\zeta .
$$

The equation above is the boundary, up to reordering of wires and omitting the clean work register of the earlier machine. The implementation distinguishes three kinds of wires.

| Wire | Input side | Output side |
|---|---|---|
| Program | Supplied by the caller | Ports of the return value and of external arguments |
| Environment | The arXiv paper's α, prepared in 1 | ζ may be entangled with the input; partially traced at the end |
| Work | Prepared in 0 for `inj`; may be borrowed for `close` | Returns to zero, or restores the borrowed state |

In particular, ζ must **not** be included in the zero check of `run_clean`. The environment leaves as an ordinary output of the signed circuit.

### Handling of each construct

1. **meas.** Apply CX to the input and a fresh α, use the original wire as the representation of the Bool, and send the copy to ζ. Since α is 1, the record is the complement of the input. Discarding the record dephases in the Z basis.
2. **global.** A closed definition is compiled into a template. Each instantiation `let f = F` gets fresh auxiliary ports. In `let f = F in let g = F`, f and g are distinct resources. The same f in both branches of a qif is one and the same resource. Substitutions after instantiation never renumber ports.
3. **qif.** The Q derivation tree is preserved. No new C measurement is generated inside. Channels and auxiliary ports that are already bound are matched across branches; even when arguments have the same type, the matching must never be permuted arbitrarily.
4. **classical if.** Translate into a Mux controlled by the representation of the Bool, await the first-order result, and send the control wire to a fresh ζ. Within the scope of the arXiv paper, its own auxiliary-wire adjustment is used. When general `inj` is involved, the following global adjustment works. Make the auxiliary inputs and outputs of the two branches mutually fresh and take their union. Provide each α with a dedicated extra output and route unused α's there. Fill the extra outputs of the α's in use, and the ζ's of the unused side, with pure constant states; the constants can be generated from `I ≅ 1` and `inj`. The two branches then agree in type and port set, and since the control wire is discarded, no interference between the branches remains. This adjustment is **not** used for quantum qif.
5. **Bool boundary.** Classical inputs are embedded as diagonal states in the computational basis, and only classical outputs are read out in that basis. Ordinary quantum outputs are kept.

## 4 Fixed strategy and optimisation

The reference implementation is a left-to-right post-order traversal of the typing derivation. A Mux is visited in the order control, arm 0, arm 1. A cut composes positive wires ordinarily and eliminates negative wires in a fixed order. The non-signalling condition for the wires being closed uses the earlier lemma for pure derivations. At the stage where inverse circuits are built, no actual measurement or trace remains.

The following rewrite is tried first, on the typed pure intermediate representation.

~~~text
let h ◁ q = Mux(c,t,e) in (h x ◁ q)
    → Mux(c, t x, e x)
~~~

The conditions are: the resources of x are disjoint from those of c, t, e; q is returned unchanged; and the two x's use the same resources. Restricting both sides to the block of each control basis state yields the same application, so the linear maps agree on superpositions as well. Then values are substituted and β-reduced. Instantiation of inputs and numbering of auxiliary ports have already been completed at this point.

Optimisation is a single left-to-right pass; the same pass is not reapplied recursively to subtrees it generated. If a size budget is exceeded, the original tree is restored and processed by an ordinary cut. Hence progress never depends on whether the optimisation succeeds. Other candidates are removal of inverse gate pairs (phases included), merging of controlled permutations, and DAG sharing of identical circuits. A rewrite that is equivalent as a standalone channel must, to be performed inside a pure branch, also preserve relative phases and the correspondence of environments.

## 5 Verification and the split of proofs

**Type preservation and totality.** Set up an induction that constructs a pure derivation and a port table from a source-language derivation. Expansion of globals uses definition order. After the translation, reduce to progress and termination of the existing machine. Progress here is a property of the compiler's construction.

**Semantic preservation.** When the external inputs and outputs are first-order, the goal is to show the following, using the compiled effective isometry V.

$$
\llbracket M\rrbracket_{\rm CPM}(\rho)
= r_A\left(\operatorname{Tr}_{\zeta}
   [V(s_\Delta(\rho)\otimes |1\cdots1\rangle\langle1\cdots1|_\alpha)V^\dagger]\right).
$$

s and r are the encoding and read-out of Bool. For higher-order intermediate terms, the relation given by focussed orthogonality from the arXiv paper's appendix is used. Since Q types contain no Bool, the comparison model can interpret seq as tensor and use the lemmas on diagonal relations. Since higher-order qif and the BV rules are confined to Q, it suffices to show that both projections yield the same pure linear map. On the other hand, the side that proves legality of circuit generation keeps seq. The information needed by the two proofs can thus be separated. A proof for the whole integrated language is a goal for future work.

**QC-QC.** Circuit generation for a known implementation uses U† and controlled-U. The property that an external channel is called exactly once per history does not follow from this. On a path that preserves external slots, first recognise the scope of the arXiv paper's existing theorems; anything else is left undecided until a separate proof is obtained that preserves the number of calls while eliminating higher-order cuts.

## 6 Measurements and implementation order

The accompanying `qcqc_bridge.py` is a hand dilation of the opening example. For Dz and Dx it uses a one-environment-bit implementation combining measurement and re-preparation. Place it in the same directory as `qif_machine.py` and run `python qcqc_bridge.py` with Python 3.10 or later and NumPy. (In this repository both files live in `python/`, so run `python3 python/qcqc_bridge.py` from the repository root.) The Python prototype has no parser, no general dilation and no automatic optimisation; these are implemented in the Lean compiler.

The reference value is built independently from Kraus operators Fᵢ, Gⱼ. Reordering the outputs to control, target gives the following.

$$
K_{ij}=|0\rangle\langle0|\otimes F_iG_j+
       |1\rangle\langle1|\otimes G_jF_i .
$$

The input is |+⟩ ⊗ |0⟩ and the control is read in the X basis. The Choi error is the maximum, over matrix entries, of the absolute difference from the expected channel.

| Case | Negative-port closures | Records incl. permutations | Choi error | P(+) |
|---|---:|---:|---:|---:|
| Composed while still higher-order | 3 | 934 | 1.22 × 10⁻¹⁵ | 0.75 |
| Rewrite above applied by hand | 0 | 44 | 2.47 × 10⁻³² | 0.75 |
| Environment basis of the same channel changed in both branches simultaneously | 3 | — | 2.66 × 10⁻¹⁵ | 0.75 |
| Environment deliberately swapped by execution order in one branch only | — | — | 0.25 | 0.50 |

Record counts are the numbers of circuit records in the implementation, not counts of two-qubit gates on hardware. The last case is still trace preserving, so a normalisation check alone cannot detect the error.

**First implementation units** (of the Python prototype; the Lean counterparts are listed in the [manual](manual.md))

1. `surface.py / check.py` Annotated AST, binding IDs, Q/C modes, linear usage sets, convention conversion for the two dialects. Negative examples: premature await, and mixing up bindings between branches.
2. `dilate.py / ports.py` Implement meas, Bool, classical if, global and environment IDs. Replace the hand-written translation and pass the Choi tests above.
3. `simplify.py` The rule that pushes applications inward, and β-reduction. Check that with and without optimisation the results agree up to isometries with fixed environment bases.
4. `emit.py` Output of qubit circuits over a restricted target gate set. First, use the gate sequences of the existing Python code as the reference for checking. Encoding of general qudits and gate decomposition for hardware are separate passes.
