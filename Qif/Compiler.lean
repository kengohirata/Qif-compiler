import Qif.Dilate
import Qif.Simplify
import Qif.Machine.Stack

/-!
# The compiler pipeline

`C-term --dilate--> Q-term over Γ♯ α ζ --simplify?--> Q-term --prep, eval, read (machine)-->
forward instruction list --toCircuit--> structured circuit --lower--> flat qubit circuit`.

The pure back end is the deterministic stack machine (`docs/operational-semantics.tex` §4,
`docs/manual.md` §4) (`Qif.normalize`): it threads the preparation qubits of register injections (`Term.prep`),
quotes the context, evaluates, and reads the plan back as a **forward** list of named gates,
controls and wire permutations.  No pass inverts a gate; there are no closure ancillas and no
work registers.  The only extra wires are the `z` zero-initialised preparation qubits of
`inj`.

`Compiled Γ a` arranges the machine's normal list (`Γ⁺ Z a⁻ → a⁺ Γ⁻`) on the wire order of
the pure semantics `⟦t⟧_Q : Γ⁺ a⁻ → Γ⁻ a⁺`, with the preparation qubits last:
`circ : Circuit (inputs Γ a ++ qs z) (outputs Γ a)`.  Correctness (`QifProof/Machine/Root.lean`):
on zero preparation qubits the circuit **is** `⟦t⟧_Q`, for every pure derivation, and the
machine terminates for every pure derivation.

The machine runs with a step budget (`Options.fuel`); the termination theorem guarantees that
a large enough budget always suffices, and the soundness theorem holds for every budget.
-/

namespace Qif

/-- Counts of the preparation context (all of type `Q`). -/
theorem Term.zctx_cnt {Γ : Ctx} {A : Ty} (t : Term .q Γ A) (s : Bool) :
    ctxCnt s t.zctx = if s then t.zctx.length else 0 := by
  rw [ctx_eq_replicate t.zctx (Term.zctx_Q t), ctxCnt_replicateQ, List.length_replicate]

/-- Width of a compiled list: `Γ⁺ + a⁻ + z`. -/
abbrev cwidth (Γ : Ctx) (a : Ty) (z : Nat) : Nat := ctxCnt true Γ + a.neg + z

/-- The verified compilation of a pure derivation `Γ ⊢ a`. -/
structure Compiled (Γ : Ctx) (a : Ty) where
  /-- Number of zero-initialised preparation qubits (register injections). -/
  z : Nat
  /-- The forward instruction list on `Γ⁺ a⁻ Z → Γ⁻ a⁺`. -/
  list : Circ (cwidth Γ a z)
  /-- Wire balance `Γ⁺ + a⁻ + z = Γ⁻ + a⁺`. -/
  balance : ctxCnt true Γ + a.neg + z = ctxCnt false Γ + a.pos

namespace Compiled

theorem inputs_eq {Γ : Ctx} {a : Ty} (c : Compiled Γ a) :
    inputs Γ a ++ qs c.z = qs (cwidth Γ a c.z) := by
  simp only [inputs, ctxPorts_eq, Ty.ports_eq, ← qs_add]

theorem outputs_eq {Γ : Ctx} {a : Ty} (c : Compiled Γ a) : qs (cwidth Γ a c.z) = outputs Γ a := by
  simp only [outputs, ctxPorts_eq, Ty.ports_eq, ← qs_add, cwidth, c.balance]

/-- The structured circuit `Γ⁺ a⁻ Z → Γ⁻ a⁺`. -/
def circ {Γ : Ctx} {a : Ty} (c : Compiled Γ a) : Circuit (inputs Γ a ++ qs c.z) (outputs Γ a) :=
  .recast c.inputs_eq ⨾ c.list.toCircuit ⨾ .recast c.outputs_eq

/-- Number of instruction-list nodes. -/
def size {Γ : Ctx} {a : Ty} (c : Compiled Γ a) : Nat := c.list.size

end Compiled

/-- Arrange the machine's normal list `Γ⁺ Z a⁻ → a⁺ Γ⁻` on `Γ⁺ a⁻ Z → Γ⁻ a⁺` (two fixed
wire permutations). -/
def arrange {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (D : Circ (normWidth t)) :
    Circ (cwidth Γ a t.zctx.length) :=
  have h₁ := ctxCnt_append true Γ t.zctx
  have h₂ := t.zctx_cnt true
  have hb := t.zctx_length
  .seq (.par (.id (ctxCnt true Γ)) (.swap a.neg t.zctx.length rfl) (by simp only [cwidth]; omega))
    (.seq (D.cast (by simp only [normWidth, cwidth, ite_true] at *; omega))
      (.swap a.pos (ctxCnt false Γ) (by simp only [cwidth]; omega)))

/-- Compile a pure derivation on the machine with a step budget. -/
def compileQ (fuel : Nat) {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Except String (Compiled Γ a) :=
  match normalizeExec t fuel with
  | none => .error s!"compile: the machine did not finish within {fuel} steps"
  | some D => .ok ⟨t.zctx.length, arrange t D, t.zctx_length⟩

/-- Pipeline options. -/
structure Options where
  /-- Run `simplify` between dilation and compilation. -/
  simplify : Bool := true
  /-- Size budget of `simplify`. -/
  budget : Nat := 4096
  /-- Step budget of the machine. -/
  fuel : Nat := defaultFuel

/-- Everything produced for a C-mode derivation `Γ ⊢ a`. -/
structure CompiledProgram (Γ : Ctx) (a : Ty) where
  nIn : Nat
  nOut : Nat
  /-- The Q-mode term actually compiled (dilated, possibly simplified). -/
  body : Term .q (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit
  compiled : Compiled (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit

/-- The pipeline on a C-mode derivation. -/
def pipeline (opts : Options := {}) {Γ : Ctx} {a : Ty} (t : Term .c Γ a) :
    Except String (CompiledProgram Γ a) :=
  let d := dilate t
  let b := if opts.simplify then simplify opts.budget d.body else d.body
  match compileQ opts.fuel b with
  | .error e => .error e
  | .ok c => .ok ⟨d.nIn, d.nOut, b, c⟩

/-- The pipeline on a Q-mode derivation (no environment). -/
def pipelineQ (opts : Options := {}) {Γ : Ctx} {a : Ty} (t : Term .q Γ a) :
    Except String (Compiled Γ a) :=
  compileQ opts.fuel (if opts.simplify then simplify opts.budget t else t)

/-- A program: closed global definitions and a main derivation over an open context. -/
structure Program where
  globals : GEnv := []
  ctx : Ctx := []
  ty : Ty
  main : Term .c ctx ty

namespace Program

/-- Instantiate a global of the program (fresh `glob` node). -/
def glob? (p : Program) (name : String) (a : Ty) : Option (Term .c [] a) := p.globals.inst? name a

/-- Compile a program. -/
def compile (p : Program) (opts : Options := {}) : Except String (CompiledProgram p.ctx p.ty) :=
  pipeline opts p.main

end Program

end Qif
