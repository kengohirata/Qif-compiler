import Qif.Compiler
import Qif.Circuit.Lower
import Qif.Qasm

/-!
# Loop templates (`docs/operational-semantics.tex` §5.1, `docs/manual.md` §5)

A program with measured loops is compiled as a finite **root template** plus one finite
**loop template** per loop instance; the recursion is cut at named slots.

* `Term.renum t k`: give the outermost loops of `t` (the `cwhile` nodes not inside another loop
  body, looking through `glob` instantiations) the distinct slot numbers `k, k + 1, …`, in
  preorder.  A loop instance is a node of the inlined syntax tree: a loop bound once by
  `let f = while … in …` is **one** instance, however many times `f` is used (e.g. in both arms
  of a `qif`), and two instantiations of a global loop are two instances.
* `stepTerm`: the one-step template (4) of a loop `while(x. S)`,
  `λx. let (b, y) = S[x] in if b then next(y) else y`, where `next` is the slot `0` and the
  loops of `S` are the child slots `1 … m`.
* Each template is dilated and compiled by the **finite** compiler (`Qif.pipeline`), where a
  slot is the opaque gate `Gate.call i |X♯|` (`Qif.Dilate.slotQ`), and lowered to a flat
  circuit (`Qif.lower`).  A loop template keeps its state on the same physical qubits at both
  ends (a final SWAP fix-up, `Qif.fixup`), and its local environment inputs (`α` in `|1⟩`, `z`
  in `|0⟩`) and environment sinks share one block of positions (they have the same number by
  the width equation, `nOut = nIn + z`).

The result, `WProgram`, is a finite table: the root code and the loop codes, each with its
child table `slot ↦ template id` (slot `0` of a loop points back to the loop itself).  No
dimension is ever needed for an unexpanded slot: the `while` back end (`Qif/While/Clock.lean`)
allocates the environment of a loop instance only when it unfolds it.
-/

namespace Qif

namespace While

/-- A loop instance found in a term: state type `X` (first-order) and step `S : Bool ⊗ X`. -/
structure LoopDef where
  X : Ty
  hfo : X.fo = true
  body : Term .c [X] (.tensor .bit X)

/-! ## Slot numbering -/

/-- Number the outermost loops of a term `k, k + 1, …` (preorder) and collect them.  Loop bodies
are not entered (their loops are the children of that loop's template). -/
def Term.renum : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → Nat →
    Term m Γ a × List LoopDef
  | _, _, _, .cwhile (X := X) _ hfo body, k => (.cwhile k hfo body, [⟨X, hfo, body⟩])
  | _, _, _, .var a h, _ => (.var a h, [])
  | _, _, _, .unit, _ => (.unit, [])
  | _, _, _, .gate g, _ => (.gate g, [])
  | _, _, _, .inj n N h, _ => (.inj n N h, [])
  | _, _, _, .cast a b h ha hb, _ => (.cast a b h ha hb, [])
  | _, _, _, .meas, _ => (.meas, [])
  | _, _, _, .bconst b, _ => (.bconst b, [])
  | _, _, _, .ket b, _ => (.ket b, [])
  | _, _, _, .exch e t, k => let r := Term.renum t k; (.exch e r.1, r.2)
  | _, _, _, .lam t, k => let r := Term.renum t k; (.lam r.1, r.2)
  | _, _, _, .awaitQ h t, k => let r := Term.renum t k; (.awaitQ h r.1, r.2)
  | _, _, _, .expose h t, k => let r := Term.renum t k; (.expose h r.1, r.2)
  | _, _, _, .assocL t, k => let r := Term.renum t k; (.assocL r.1, r.2)
  | _, _, _, .assocR t, k => let r := Term.renum t k; (.assocR r.1, r.2)
  | _, _, _, .interch t, k => let r := Term.renum t k; (.interch r.1, r.2)
  | _, _, _, .embed hΓ ha t, k => let r := Term.renum t k; (.embed hΓ ha r.1, r.2)
  | _, _, _, .glob n t, k => let r := Term.renum t k; (.glob n r.1, r.2)
  | _, _, _, .app s t u, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    (.app s r₁.1 r₂.1, r₁.2 ++ r₂.2)
  | _, _, _, .pair s t u, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    (.pair s r₁.1 r₂.1, r₁.2 ++ r₂.2)
  | _, _, _, .letUnit s t u, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    (.letUnit s r₁.1 r₂.1, r₁.2 ++ r₂.2)
  | _, _, _, .letPair s t u, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    (.letPair s r₁.1 r₂.1, r₁.2 ++ r₂.2)
  | _, _, _, .seq s t u, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    (.seq s r₁.1 r₂.1, r₁.2 ++ r₂.2)
  | _, _, _, .letSeq s s' t u v, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    let r₃ := Term.renum v (k + r₁.2.length + r₂.2.length)
    (.letSeq s s' r₁.1 r₂.1 r₃.1, r₁.2 ++ r₂.2 ++ r₃.2)
  | _, _, _, .mux s t u v, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    let r₃ := Term.renum v (k + r₁.2.length + r₂.2.length)
    (.mux s r₁.1 r₂.1 r₃.1, r₁.2 ++ r₂.2 ++ r₃.2)
  | _, _, _, .cif h s t u v, k =>
    let r₁ := Term.renum t k; let r₂ := Term.renum u (k + r₁.2.length)
    let r₃ := Term.renum v (k + r₁.2.length + r₂.2.length)
    (.cif h s r₁.1 r₂.1 r₃.1, r₁.2 ++ r₂.2 ++ r₃.2)

/-! ## The one-step template (4) -/

/-- `λx. let (b, y) = S[x] in if b then next(y) else y` (`docs/operational-semantics.tex` §5.1), with
`S` the renumbered step (child slots `1 … m`) and `next = cwhile 0 S₀` the slot `0`.  The `if`
has arms `(false, true) = (exit: y, continue: next y)`. -/
def stepTerm (X : Ty) (hfo : X.fo = true) (S : Term .c [X] (.tensor .bit X))
    (S₀ : Term .c [X] (.tensor .bit X)) : Term .c [] (.arr X X) :=
  .lam (.letPair (.left .nil) S
    (.cif hfo (.left (.right .nil)) (.var .bit rfl) (.var X rfl)
      (.app (.right .nil) (.cwhile 0 hfo S₀) (.var X rfl))))

/-! ## Compiled templates -/

/-- A compiled template on its local qubits `0 … N-1`, `N = nIn + w + z`: the `α` inputs
`0 … nIn-1` (prepared in `|1⟩`), the state `nIn … nIn+w-1`, the zero inputs
`nIn+w … N-1` (prepared in `|0⟩`).  After `gates` the state is back on `nIn … nIn+w-1` and the
`nIn + z` environment sinks are on the other positions, in sink order.  `call i k` gates are the
slots; `children` maps a slot to its template. -/
structure TCode where
  /-- State width `|X♯|`. -/
  w : Nat
  /-- Environment inputs `α` (`|1⟩`). -/
  nIn : Nat
  /-- Zero inputs of register injections (`|0⟩`). -/
  z : Nat
  /-- The flat gates (slots included). -/
  gates : List FlatGate
  /-- `(slot, template id)`. -/
  children : List (Nat × Nat)
  /-- State type (for printing). -/
  stateTy : Ty
  deriving Repr

namespace TCode

/-- Size of the environment block of one instance: `nIn` inputs `α` and `z` zero inputs, which
are also the positions of its `nIn + z` sinks. -/
def envSize (c : TCode) : Nat := c.nIn + c.z

/-- Number of local qubits. -/
def nQ (c : TCode) : Nat := c.nIn + c.w + c.z

/-- Number of slot gates. -/
def calls (c : TCode) : Nat := (c.gates.filter (·.gate.isCall)).length

end TCode

/-- The compiled root: the finite program with its loops as slots.  Qubits `0 … N-1` with
`N = nIn + argW + z`: inputs `α` (`0 … nIn-1`), the program arguments, the zero inputs;
`outputs` lists the physical qubits of the sinks (first `nOut`) and of the result. -/
structure RootCode where
  nIn : Nat
  nOut : Nat
  z : Nat
  argW : Nat
  resW : Nat
  flat : FlatCircuit
  children : List (Nat × Nat)
  deriving Repr

namespace RootCode

/-- Number of root qubits. -/
def nQ (c : RootCode) : Nat := c.flat.nQubits

/-- Physical qubits of the program arguments. -/
def argQubits (c : RootCode) : List Nat := (List.range c.argW).map (c.nIn + ·)

/-- Physical qubits of the result. -/
def resQubits (c : RootCode) : List Nat := c.flat.outputs.drop c.nOut

end RootCode

/-- A compiled program with loops: the root and the template table. -/
structure WProgram where
  root : RootCode
  codes : List TCode
  /-- Wire roles of the root circuit (`Qif.Qasm.annot` of its finite compilation). -/
  annot : Qasm.Annot

/-- Lower a compiled template. -/
def lowerCompiled {Γ : Ctx} {a : Ty} (art : CompiledProgram Γ a) : Except String FlatCircuit :=
  match lower art.compiled.circ with
  | .ok f => .ok f
  | .error e => .error s!"lowering failed: {e}"

/-- The local state positions `nIn … nIn+w-1` and environment positions (`α` then `z`). -/
def envPositions (nIn w z : Nat) : List Nat := List.range nIn ++ (List.range z).map (nIn + w + ·)

/-- The SWAP fix-up that puts the state back on `nIn … nIn+w-1` and the sinks on the environment
positions (in order). -/
def homeFixup (nIn w z : Nat) (outputs : List Nat) : List FlatGate :=
  fixup outputs (envPositions nIn w z ++ (List.range w).map (nIn + ·))

/-- Does every slot gate act on a register of the right width and carry a known slot? -/
def slotsOk (gs : List FlatGate) (slots : List Nat) : Bool :=
  gs.all fun g => match g.gate with
    | .call i k => slots.contains i && g.targets.length == k
    | _ => true

/-- Compile one loop template: the step term (4) through the finite pipeline and the flat
lowering, plus the home fix-up.  Returns the code (without children) and the loops of the
step. -/
def compileStep (opts : Options) (L : LoopDef) : Except String (TCode × List LoopDef) := do
  let (S, kids) := Term.renum L.body 1
  let t := stepTerm L.X L.hfo S L.body
  let art ← pipeline opts t
  let f ← lowerCompiled art
  let w := L.X.eraseBit.pos
  let nIn := art.nIn
  let z := art.compiled.z
  if f.nQubits != nIn + w + z || art.nOut != nIn + z then
    throw s!"while: internal error (template layout {f.nQubits} ≠ {nIn} + {w} + {z})"
  let gates := f.gates ++ homeFixup nIn w z f.outputs
  if !slotsOk gates (List.range (kids.length + 1)) then
    throw "while: internal error (a slot of a template has the wrong width)"
  pure (⟨w, nIn, z, gates, [], L.X⟩, kids)

/-- Compile a forest of loop instances, numbering templates from `next` in preorder.  Returns
the codes (`codes[i]` has id `next + i`) and the id of each tree.  `fuel` bounds the total
number of loop nodes (the size of the program suffices). -/
def compileForest (opts : Options) : Nat → List LoopDef → Nat →
    Except String (List TCode × List Nat)
  | _, [], _ => .ok ([], [])
  | 0, _ :: _, _ => .error "while: loops nested too deeply"
  | fuel + 1, L :: Ls, next => do
    let (c, kids) ← compileStep opts L
    let (kc, kidIds) ← compileForest opts fuel kids (next + 1)
    let (rc, restIds) ← compileForest opts fuel Ls (next + 1 + kc.length)
    let ch := (0, next) :: (kidIds.zipIdx.map fun (id, i) => (i + 1, id))
    pure ({ c with children := ch } :: kc ++ rc, next :: restIds)

/-- Compile a program with loops: the root (slots `1 … m`) and all templates.  `names` are the
source names of the parameters of `main` (wire labels). -/
def compileWhile (p : Program) (opts : Options := {}) (names : List String := []) :
    Except String WProgram := do
  if !p.ctx.isEmpty then throw "while: the entry of a program with loops must be closed"
  let (main, kids) := Term.renum p.main 1
  let art ← pipeline opts main
  let f ← lowerCompiled art
  let (codes, ids) ← compileForest opts (p.main.size + 1) kids 0
  let argW := (p.ty.eraseBit.ports false).length
  let resW := (p.ty.eraseBit.ports true).length
  if !slotsOk f.gates (List.range (kids.length + 1)) then
    throw "while: internal error (a slot of the root has the wrong width)"
  let ch := ids.zipIdx.map fun (id, i) => (i + 1, id)
  pure ⟨⟨art.nIn, art.nOut, art.compiled.z, argW, resW, f, ch⟩, codes, Qasm.annot art f names⟩

end While

end Qif
