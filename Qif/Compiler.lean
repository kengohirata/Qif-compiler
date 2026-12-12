import Qif.Dilate
import Qif.Simplify
import Qif.Compile

/-!
# The compiler pipeline (`docs/architecture-plan.md` §8.5)

`C-term --dilate--> Q-term over Γ♯ α ζ --simplify?--> Q-term --compile--> circuit`.

Every stage is a total, structurally recursive Lean function (so the kernel can evaluate the
whole pipeline on concrete programs).  `Passes` packages the three passes; `passes` is the
concrete instance.  Programs with reusable closed globals are `Program`s: a `GEnv` of closed
C-mode definitions, instantiated by `GEnv.inst?`/`Program.glob` (every use is a fresh `glob`
node, so dilation gives each instantiation fresh environment wires).
-/

namespace Qif

/-- The three compiler passes. -/
structure Passes where
  dilate : {Γ : Ctx} → {a : Ty} → Term .c Γ a → Dilated Γ a
  simplify : {Γ : Ctx} → {a : Ty} → Term .q Γ a → Term .q Γ a
  compile : {Γ : Ctx} → {a : Ty} → Term .q Γ a → Compiled Γ a

/-- The concrete passes. -/
def passes (budget : Nat := 4096) : Passes where
  dilate := dilate
  simplify := simplify budget
  compile := compile

/-- Pipeline options. -/
structure Options where
  /-- Run `simplify` between dilation and compilation. -/
  simplify : Bool := true
  /-- Size budget of `simplify`. -/
  budget : Nat := 4096

/-- Everything produced for a C-mode derivation `Γ ⊢ a`. -/
structure Artifact (Γ : Ctx) (a : Ty) where
  nIn : Nat
  nOut : Nat
  /-- The Q-mode term actually compiled (dilated, possibly simplified). -/
  body : Term .q (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit
  compiled : Compiled (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit

/-- Run the passes. -/
def Passes.run (P : Passes) (simp : Bool) (t : Term .c Γ a) : Artifact Γ a :=
  let d := P.dilate t
  let b := if simp then P.simplify d.body else d.body
  ⟨d.nIn, d.nOut, b, P.compile b⟩

/-- The pipeline on a C-mode derivation. -/
def pipeline (opts : Options := {}) (t : Term .c Γ a) : Artifact Γ a :=
  (passes opts.budget).run opts.simplify t

/-- The pipeline on a Q-mode derivation (no environment). -/
def pipelineQ (opts : Options := {}) (t : Term .q Γ a) : Compiled Γ a :=
  compile (if opts.simplify then simplify opts.budget t else t)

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
def compile (p : Program) (opts : Options := {}) : Artifact p.ctx p.ty := pipeline opts p.main

end Program

end Qif
