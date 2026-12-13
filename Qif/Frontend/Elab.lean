import Qif.Frontend.Parser
import Qif.Compiler

/-!
# Elaborator (`docs/architecture-plan.md` §10.2, steps 3–5)

Two passes, both total and structurally recursive (so the kernel can run them):

1. **Inference** (`infer`, monad `EM`): name resolution (locals, then globals, then gates and
   `I`), fresh binder ids, Q/C modes (`embed { … }` switches to Q), first-order unification over
   `ITy` (types with metavariables; λ-binders need no annotation), linear usage sets (every
   linear variable is used exactly once), branch-resource equality of `qif`/`if`, the shape of
   `let h ◁ q`, and the dialect's arm order.  Its output is a `Core` tree with binder ids.
2. **Construction** (`build`): with the final substitution, the intrinsic derivation
   `Term m Γ a` is assembled bottom-up.  The type-dependent side conditions (`await`/`expose`
   first-order, `if` first-order, Bool-free contexts of `embed`, the `qcqc` first-order `qif`)
   are decided here on fully known types.

**Canonical contexts.**  A context is the list of free binder ids of a subterm, sorted by
*decreasing* id.  Ids increase along the binding structure, so the variable bound by the
nearest binder is always the head of its body's context: `lam`, `letPair` and `letSeq` find
their binders in place and no `exch` is needed (a defensive `Exchange` via `Split.toFront` is
still synthesised should a binder ever not be at the head).  `Split`s are merges of two sorted
lists, and the two arms of a `qif` with the same set of linear variables have literally the
same ordered context `Δ`, whatever the textual order of use.
-/

namespace Qif.Frontend

open Qif

/-! ## Types with metavariables -/

/-- Inference types: `Ty` with metavariables. -/
inductive ITy where
  | mvar (n : Nat)
  | one | bit
  | qreg (k : Nat)
  | tensor (a b : ITy)
  | seq (a b : ITy)
  | arr (a b : ITy)
  deriving DecidableEq, Repr, Inhabited

namespace ITy

/-- A qubit. -/
abbrev qubit : ITy := .qreg 1

/-- Embed a core type. -/
def ofTy : Ty → ITy
  | .one => .one
  | .bit => .bit
  | .qreg k => .qreg k
  | .tensor a b => .tensor (ofTy a) (ofTy b)
  | .seq a b => .seq (ofTy a) (ofTy b)
  | .arr a b => .arr (ofTy a) (ofTy b)

/-- Does `Bool` occur? -/
def hasBit : ITy → Bool
  | .bit => true
  | .tensor a b | .seq a b | .arr a b => hasBit a || hasBit b
  | _ => false

/-- Does a metavariable occur? -/
def hasMVar : ITy → Bool
  | .mvar _ => true
  | .tensor a b | .seq a b | .arr a b => hasMVar a || hasMVar b
  | _ => false

/-- Occurs check. -/
def occurs (i : Nat) : ITy → Bool
  | .mvar j => i == j
  | .tensor a b | .seq a b | .arr a b => occurs i a || occurs i b
  | _ => false

/-- Replace the metavariable `i` by `t`. -/
def substMeta (i : Nat) (t : ITy) : ITy → ITy
  | .mvar j => if i == j then t else .mvar j
  | .tensor a b => .tensor (substMeta i t a) (substMeta i t b)
  | .seq a b => .seq (substMeta i t a) (substMeta i t b)
  | .arr a b => .arr (substMeta i t a) (substMeta i t b)
  | u => u

/-- Back to a core type, if no metavariable is left. -/
def toTy? : ITy → Option Ty
  | .mvar _ => none
  | .one => some .one
  | .bit => some .bit
  | .qreg k => some (.qreg k)
  | .tensor a b => do pure (.tensor (← toTy? a) (← toTy? b))
  | .seq a b => do pure (.seq (← toTy? a) (← toTy? b))
  | .arr a b => do pure (.arr (← toTy? a) (← toTy? b))

/-- Printing at a precedence level (as `renderTyP`); metavariables print as `?n`. -/
def renderP : Nat → ITy → String
  | _, .mvar n => s!"?{n}"
  | _, .one => "I"
  | _, .bit => "Bool"
  | _, .qreg k => if k = 1 then "Q" else s!"qreg {k}"
  | p, .tensor a b => parenIf (2 ≤ p) s!"{renderP 2 a} ⊗ {renderP 1 b}"
  | p, .seq a b => parenIf (2 ≤ p) s!"{renderP 2 a} ◁ {renderP 1 b}"
  | p, .arr a b => parenIf (1 ≤ p) s!"{renderP 2 a} ⊸ {renderP 0 b}"

/-- Printing. -/
def render (t : ITy) : String := renderP 0 t

end ITy

/-- An idempotent substitution: no bound metavariable occurs in any right-hand side. -/
abbrev Subst := List (Nat × ITy)

/-- Apply a substitution (one pass suffices by idempotence). -/
def zonk (σ : Subst) : ITy → ITy
  | .mvar i => (σ.lookup i).getD (.mvar i)
  | .tensor a b => .tensor (zonk σ a) (zonk σ b)
  | .seq a b => .seq (zonk σ a) (zonk σ b)
  | .arr a b => .arr (zonk σ a) (zonk σ b)
  | t => t

/-- Bind `i := t` (`t` zonked, `i ∉ t`), keeping the substitution idempotent. -/
def bindMeta (σ : Subst) (i : Nat) (t : ITy) : Subst :=
  (i, t) :: σ.map fun e => (e.1, ITy.substMeta i t e.2)

/-- First-order unification (fuel bounds the recursion depth). -/
def unifyF : Nat → Subst → ITy → ITy → Option Subst
  | 0, _, _, _ => none
  | n + 1, σ, a, b =>
    match zonk σ a, zonk σ b with
    | .mvar i, .mvar j => if i == j then some σ else some (bindMeta σ i (.mvar j))
    | .mvar i, t => if t.occurs i then none else some (bindMeta σ i t)
    | t, .mvar i => if t.occurs i then none else some (bindMeta σ i t)
    | .one, .one => some σ
    | .bit, .bit => some σ
    | .qreg d, .qreg e => if d == e then some σ else none
    | .tensor a₁ b₁, .tensor a₂ b₂ => (unifyF n σ a₁ a₂).bind fun σ => unifyF n σ b₁ b₂
    | .seq a₁ b₁, .seq a₂ b₂ => (unifyF n σ a₁ a₂).bind fun σ => unifyF n σ b₁ b₂
    | .arr a₁ b₁, .arr a₂ b₂ => (unifyF n σ a₁ a₂).bind fun σ => unifyF n σ b₁ b₂
    | _, _ => none

/-! ## Inference state -/

/-- A binder, for error messages. -/
structure Binder where
  id : Nat
  name : Ident
  pos : Pos
  ty : ITy

/-- Inference state: counters, the substitution and the binder table. -/
structure St where
  nextMeta : Nat
  nextId : Nat
  subst : Subst
  binders : List Binder

/-- The initial state. -/
def St.init : St := ⟨0, 0, [], []⟩

/-- A type, zonked and printed. -/
def St.tyStr (s : St) (t : ITy) : String := (zonk s.subst t).render

/-- The source name of a binder (`(pattern)` for the hidden binder of a pattern). -/
def nameStr (x : Ident) : String := if x.isEmpty then "(pattern)" else identStr x

/-- `name : A`, or just `name` while the type is still unknown. -/
def St.typed (s : St) (name : String) (t : ITy) : String :=
  let z := zonk s.subst t
  if z.hasMVar then name else s!"{name} : {z.render}"

/-- A binder, printed as `'x' : A (bound at l:c)`. -/
def St.binderStr (s : St) (i : Nat) : String :=
  match s.binders.find? (·.id == i) with
  | some b => s!"{s.typed s!"'{nameStr b.name}'" b.ty} (bound at {b.pos.render})"
  | none => s!"#{i}"

/-- The position of a binder. -/
def St.binderPos (s : St) (i : Nat) (dflt : Pos) : Pos :=
  match s.binders.find? (·.id == i) with
  | some b => b.pos
  | none => dflt

/-- Linear usage: binder id and position of the use. -/
abbrev Usage := List (Nat × Pos)

/-- A usage set, printed as `{x : A, y : B}`. -/
def St.useStr (s : St) (u : Usage) : String :=
  let items := u.map fun e =>
    match s.binders.find? (·.id == e.1) with
    | some b => s!"{s.typed (nameStr b.name) b.ty} (bound at {b.pos.render})"
    | none => s!"#{e.1}"
  "{" ++ ", ".intercalate items ++ "}"

/-- The inference monad. -/
abbrev EM := StateT St (Except FrontendError)

/-- Fail with a message computed from the current state. -/
def failE {α : Type} (k : ErrKind) (p : Pos) (msg : St → String) : EM α :=
  fun s => .error ⟨k, p, msg s⟩

/-- A fresh metavariable. -/
def freshMeta : EM ITy := fun s => .ok (.mvar s.nextMeta, { s with nextMeta := s.nextMeta + 1 })

/-- A fresh binder id (recorded in the binder table). -/
def freshId (x : Ident) (p : Pos) (τ : ITy) : EM Nat := fun s =>
  .ok (s.nextId, { s with nextId := s.nextId + 1, binders := ⟨s.nextId, x, p, τ⟩ :: s.binders })

/-- Unify `expected` with `actual`; on failure a `TypeMismatch` explaining `what`. -/
def unify (expected actual : ITy) (p : Pos) (what : String) : EM Unit := fun s =>
  match unifyF 4096 s.subst expected actual with
  | some σ => .ok ((), { s with subst := σ })
  | none => .error ⟨.typeMismatch, p,
      s!"{what}: expected {s.tyStr expected}, but got {s.tyStr actual}"⟩

/-- Disjoint union of usage sets (`LinearDuplicate` otherwise). -/
def joinUse (u₁ u₂ : Usage) : EM Usage := fun s =>
  match u₂.find? (fun e => u₁.any (·.1 == e.1)) with
  | some (i, p) =>
    let p₁ := match u₁.find? (·.1 == i) with
      | some e => e.2
      | none => p
    .error ⟨.linearDuplicate, p, s!"linear variable {s.binderStr i} is used more than once \
      (first use at {p₁.render}, second use at {p.render}); linear variables are used exactly once"⟩
  | none => .ok (u₁ ++ u₂, s)

/-- Discharge a binder from a usage set (`LinearUnused` if it was never used). -/
def removeBinder (i : Nat) (u : Usage) : EM Usage := fun s =>
  if u.any (·.1 == i) then .ok (u.filter (·.1 != i), s)
  else .error ⟨.linearUnused, s.binderPos i ⟨0, 0⟩, s!"linear variable {s.binderStr i} is never \
    used; every linear variable must be used exactly once"⟩

/-- The two branches of a conditional consume the same linear variables (by binder id). -/
def sameUse (what : String) (p : Pos) (u₁ u₂ : Usage) (l₁ l₂ : String) : EM Unit := fun s =>
  if u₁.all (fun e => u₂.any (·.1 == e.1)) && u₂.all (fun e => u₁.any (·.1 == e.1)) then
    .ok ((), s)
  else .error ⟨.branchResourceMismatch, p, s!"the branches of {what} must consume exactly the \
    same linear variables: the {l₁} branch uses {s.useStr u₁}, the {l₂} branch uses {s.useStr u₂}"⟩

/-- Q-mode only constructs. -/
def needQ (m : Mode) (p : Pos) (what : String) : EM Unit :=
  match m with
  | .q => pure ()
  | .c => failE .qOnlyInCMode p fun _ =>
      what ++ " is a Q-mode construct; write it inside embed { … }"

/-! ## Core trees -/

/-- The output of inference: binder ids instead of names, dialect already applied. -/
inductive Core where
  | var (id : Nat) (ty : ITy) (name : Ident) (pos : Pos)
  | unit
  | lam (id : Nat) (body : Core)
  | app (f x : Core)
  | pair (a b : Core)
  | letUnit (t u : Core)
  | letPair (ida idb : Nat) (t u : Core)
  | gate (g : Gate)
  | inj (n N : Nat)
  /-- `I = λy. y : Q ⊸ Q`. -/
  | idQ
  /-- `|0⟩`/`|1⟩`: `ket` in C-mode, `inj 1 2 (cast ())` (and `X` of it) in Q-mode. -/
  | ket (b : Bool)
  | seq (a b : Core)
  | letSeq (idh idq : Nat) (t u₁ u₂ : Core)
  | post (op : PostOp) (t : Core) (pos : Pos)
  /-- `mux c arm₀ arm₁`. -/
  | mux (c a₀ a₁ : Core) (pos : Pos)
  /-- `swap (await (mux c arm₀ arm₁))` (dialect `qcqc`). -/
  | qcqc (c a₀ a₁ : Core) (pos : Pos)
  | embed (t : Core) (pos : Pos)
  | meas
  | bconst (b : Bool)
  /-- Classical `if`, arms `(false, true) = (else, then)`. -/
  | cif (c a₀ a₁ : Core) (pos : Pos)
  /-- A fresh instantiation of the global number `gid`. -/
  | glob (gid : Nat)
  /-- `while (x : τ) => body`: binder `id` (the state), state type `τ`. -/
  | whileC (id : Nat) (ty : ITy) (body : Core) (pos : Pos)
  deriving Inhabited

/-- Gates by name. -/
def gateOf? : Ident → Option Gate
  | [88] => some .x                       -- X
  | [89] => some .y                       -- Y
  | [90] => some .z                       -- Z
  | [72] => some .h                       -- H
  | [83] => some .s                       -- S
  | [83, 100, 103] => some .sdg           -- Sdg
  | [84] => some .t                       -- T
  | [84, 100, 103] => some .tdg           -- Tdg
  | [67, 88] => some .cx                  -- CX
  | [67, 90] => some .cz                  -- CZ
  | [83, 87, 65, 80] => some .swap        -- SWAP
  | [67, 67, 88] => some .ccx             -- CCX
  | _ => none

/-- `I`. -/
def identityIdent : Ident := [73]

/-- A global by name: its index and type. -/
def findGlobal (x : Ident) : List (Ident × Ty) → Nat → Option (Nat × Ty)
  | [], _ => none
  | (y, a) :: gs, i => if x == y then some (i, a) else findGlobal x gs (i + 1)

/-- A local variable in scope. -/
structure Local where
  name : Ident
  id : Nat
  ty : ITy
  mode : Mode

/-- Result of inference: core tree, type and linear usage. -/
abbrev Inf := Core × ITy × Usage

/-- A type annotation (in Q-mode `Bool` is rejected). -/
def ofSTy (m : Mode) (p : Pos) : STy → EM ITy
  | .q => pure .qubit
  | .bool =>
    match m with
    | .c => pure .bit
    | .q => failE .boolInQMode p fun _ =>
        "the classical type Bool cannot be used inside embed { … } (Q-mode is Bool-free)"
  | .unit => pure .one
  | .qreg k => pure (.qreg k)
  | .tensor a b => do pure (.tensor (← ofSTy m p a) (← ofSTy m p b))
  | .seq a b => do pure (.seq (← ofSTy m p a) (← ofSTy m p b))
  | .arr a b => do pure (.arr (← ofSTy m p a) (← ofSTy m p b))

/-- The type of a binder: its annotation or a fresh metavariable. -/
def annTy (m : Mode) (p : Pos) : Option STy → EM ITy
  | none => freshMeta
  | some a => ofSTy m p a

/-- The name bound by a variable pattern (empty for compound patterns). -/
def patName : Pat → Ident
  | .var x _ _ => x
  | _ => []

/-- Apply the annotation of a variable pattern. -/
def annotate (m : Mode) (pat : Pat) (τ : ITy) : EM Unit :=
  match pat with
  | .var x (some a) p => do
    let τa ← ofSTy m p a
    unify τa τ p s!"the annotation of '{identStr x}'"
  | _ => pure ()

/-- `let pat = rhs in k`: bind the pattern over an inferred right-hand side and continue with
the extended scope.  Variable patterns become `(λx. body) rhs`, `()` becomes `letUnit`, and
`(p ⊗ q)` becomes `letPair` (nested patterns through hidden binders). -/
def bindPat (m : Mode) : Pat → Inf → List Local → (List Local → EM Inf) → EM Inf
  | .var x ann p, (cr, tr, ur), sc, k => do
    let τ ← annTy m p ann
    unify τ tr p s!"the value bound to '{identStr x}'"
    let i ← freshId x p τ
    let (cb, tb, ub) ← k (⟨x, i, τ, m⟩ :: sc)
    let ub ← removeBinder i ub
    let u ← joinUse ur ub
    pure (.app (.lam i cb) cr, tb, u)
  | .unit p, (cr, tr, ur), sc, k => do
    unify .one tr p "the value bound to ()"
    let (cb, tb, ub) ← k sc
    let u ← joinUse ur ub
    pure (.letUnit cr cb, tb, u)
  | .pair p₁ p₂ p, (cr, tr, ur), sc, k => do
    let α ← freshMeta
    let β ← freshMeta
    unify (.tensor α β) tr p "the value bound to a ⊗-pattern"
    let ib ← freshId (patName p₂) p₂.pos β
    let ia ← freshId (patName p₁) p₁.pos α
    annotate m p₁ α
    annotate m p₂ β
    let inner : List Local → EM Inf := fun sc' =>
      if p₂.isVar then k sc'
      else bindPat m p₂ (.var ib β [] p₂.pos, β, [(ib, p₂.pos)]) sc' k
    let outer : List Local → EM Inf := fun sc' =>
      if p₁.isVar then inner sc'
      else bindPat m p₁ (.var ia α [] p₁.pos, α, [(ia, p₁.pos)]) sc' inner
    let (cb, tb, ub) ← outer (⟨patName p₁, ia, α, m⟩ :: ⟨patName p₂, ib, β, m⟩ :: sc)
    let ub ← removeBinder ia ub
    let ub ← removeBinder ib ub
    let u ← joinUse ur ub
    pure (.letPair ia ib cr cb, tb, u)

/-- The type of a structure operator applied to a term of type `τ`. -/
def postTy (op : PostOp) (τ : ITy) (p : Pos) : EM ITy := do
  let a ← freshMeta
  let b ← freshMeta
  let c ← freshMeta
  let d ← freshMeta
  match op with
  | .await =>
    unify (.seq a b) τ p "await expects a ◁-type A ◁ B"
    pure (.tensor a b)
  | .expose =>
    unify (.arr a (.seq b c)) τ p "expose expects a type A ⊸ (B ◁ C)"
    pure (.seq (.arr a b) c)
  | .assocL =>
    unify (.seq (.seq a b) c) τ p "assocL expects a type (A ◁ B) ◁ C"
    pure (.seq a (.seq b c))
  | .assocR =>
    unify (.seq a (.seq b c)) τ p "assocR expects a type A ◁ (B ◁ C)"
    pure (.seq (.seq a b) c)
  | .interch =>
    unify (.tensor (.seq a c) (.seq b d)) τ p "interch expects a type (A ◁ C) ⊗ (B ◁ D)"
    pure (.seq (.tensor a b) (.tensor c d))

/-- The result type of an application `f x` with `f : τf`, `x : τx`. -/
def appTy (τf τx : ITy) (pf px : Pos) : EM ITy := do
  let s ← get
  match zonk s.subst τf with
  | .arr a b =>
    unify a τx px "the argument of this application"
    pure b
  | .mvar _ =>
    let r ← freshMeta
    unify τf (.arr τx r) pf "the function of this application"
    pure r
  | _ => failE .typeMismatch pf fun s =>
      s!"this expression has type {s.tyStr τf}, which is not a function type, but it is applied \
        to an argument"

/-- Name resolution of a variable occurrence: locals, then globals, then gates and `I`. -/
def inferVar (gs : List (Ident × Ty)) (m : Mode) (sc : List Local) (x : Ident) (p : Pos) :
    EM Inf :=
  match sc.find? (·.name == x) with
  | some l =>
    match m, l.mode with
    | .q, .c => do
      let s ← get
      if (zonk s.subst l.ty).hasBit then
        failE .boolInQMode p fun s => s!"variable {s.binderStr l.id} has a classical (Bool) type \
          and cannot be used inside embed " ++ "{ … }; only Bool-free values can enter Q-mode"
      else pure (.var l.id l.ty x p, l.ty, [(l.id, p)])
    | _, _ => pure (.var l.id l.ty x p, l.ty, [(l.id, p)])
  | none =>
    match findGlobal x gs 0 with
    | some (g, a) =>
      match m with
      | .c => pure (.glob g, .ofTy a, [])
      | .q => failE .globalInQMode p fun _ => s!"the global '{identStr x}' cannot be instantiated \
          inside embed " ++ "{ … }; bind it outside first, e.g. let y = " ++ identStr x ++ " in …"
    | none =>
      match gateOf? x with
      | some g => pure (.gate g, .ofTy (.arr g.ty g.ty), [])
      | none =>
        if x == identityIdent then pure (.idQ, .arr .qubit .qubit, [])
        else failE .unboundVar p fun _ => s!"unknown identifier '{identStr x}'"

/-- Inference proper (structural recursion on the surface term). -/
def infer (dl : Dialect) (gs : List (Ident × Ty)) : Mode → List Local → STerm → EM Inf
  | m, sc, .var x p => inferVar gs m sc x p
  | _, _, .unit _ => pure (.unit, .one, [])
  | m, _, .bconst b p =>
    match m with
    | .c => pure (.bconst b, .bit, [])
    | .q => failE .boolInQMode p fun _ =>
        "true/false are classical (Bool) values and cannot be used inside embed { … }"
  | _, _, .ket b _ => pure (.ket b, .qubit, [])
  | m, _, .meas p =>
    match m with
    | .c => pure (.meas, .arr .qubit .bit, [])
    | .q => failE .measInQMode p fun _ =>
        "meas is a C-mode operation and cannot be used inside embed { … }; measure outside the \
          embed and bind the result"
  | _, _, .inj n N p =>
    if n ≤ N then pure (.inj n N, .arr (.qreg n) (.qreg N), [])
    else failE .typeMismatch p fun _ => s!"inj {n} {N} needs {n} ≤ {N}"
  | m, sc, .lam pat body p =>
    match pat with
    | .var x ann q => do
      let τ ← annTy m q ann
      let i ← freshId x q τ
      let (cb, tb, ub) ← infer dl gs m (⟨x, i, τ, m⟩ :: sc) body
      let ub ← removeBinder i ub
      pure (.lam i cb, .arr τ tb, ub)
    | _ => do
      let τ ← freshMeta
      let i ← freshId [] p τ
      let (cb, tb, ub) ←
        bindPat m pat (.var i τ [] p, τ, [(i, p)]) sc (fun sc' => infer dl gs m sc' body)
      let ub ← removeBinder i ub
      pure (.lam i cb, .arr τ tb, ub)
  | m, sc, .app f x _ => do
    let (cf, τf, uf) ← infer dl gs m sc f
    let (cx, τx, ux) ← infer dl gs m sc x
    let τ ← appTy τf τx f.pos x.pos
    let u ← joinUse uf ux
    pure (.app cf cx, τ, u)
  | m, sc, .pair a b _ => do
    let (ca, τa, ua) ← infer dl gs m sc a
    let (cb, τb, ub) ← infer dl gs m sc b
    let u ← joinUse ua ub
    pure (.pair ca cb, .tensor τa τb, u)
  | m, sc, .seq a b p => do
    needQ m p "a ◁-pair (a ◁ b)"
    let (ca, τa, ua) ← infer dl gs m sc a
    let (cb, τb, ub) ← infer dl gs m sc b
    let u ← joinUse ua ub
    pure (.seq ca cb, .seq τa τb, u)
  | m, sc, .letIn pat t u _ => do
    let r ← infer dl gs m sc t
    bindPat m pat r sc (fun sc' => infer dl gs m sc' u)
  | m, sc, .letSeq h hp q qp t u p => do
    needQ m p "let h ◁ q = … in (… ◁ …)"
    let (ct, τt, ut) ← infer dl gs m sc t
    let α ← freshMeta
    let β ← freshMeta
    unify (.seq α β) τt t.pos "the value bound by let h ◁ q"
    match u with
    | .seq u₁ u₂ _ => do
      let ih ← freshId h hp α
      let iq ← freshId q qp β
      let sc' : List Local := ⟨h, ih, α, m⟩ :: ⟨q, iq, β, m⟩ :: sc
      let (c₁, τ₁, us₁) ← infer dl gs m sc' u₁
      let (c₂, τ₂, us₂) ← infer dl gs m sc' u₂
      match us₁.find? (·.1 == iq), us₂.find? (·.1 == ih) with
      | some (_, pq), _ => failE .seqBinderMisuse pq fun _ => s!"'{identStr q}' is bound by the \
          right of ◁ in let {identStr h} ◁ {identStr q} and may only be used in the right \
          component of the body"
      | none, some (_, ph) => failE .seqBinderMisuse ph fun _ => s!"'{identStr h}' is bound by the \
          left of ◁ in let {identStr h} ◁ {identStr q} and may only be used in the left \
          component of the body"
      | none, none => do
        let us₁ ← removeBinder ih us₁
        let us₂ ← removeBinder iq us₂
        let inner ← joinUse us₁ us₂
        let use ← joinUse ut inner
        pure (.letSeq ih iq ct c₁ c₂, .seq τ₁ τ₂, use)
    | _ => failE .seqBinderMisuse u.pos fun _ => s!"the body of let {identStr h} ◁ {identStr q} = … \
        in … must be a ◁-pair (N₁ ◁ N₂), with {identStr h} used only in N₁ and {identStr q} \
        only in N₂"
  | m, sc, .cif c t e p => do
    match m with
    | .q => failE .boolInQMode p fun _ =>
        "the classical if (on a Bool) cannot be used inside embed { … }; use qif for quantum control"
    | .c => do
      let (cc, τc, uc) ← infer dl gs m sc c
      unify .bit τc c.pos "the condition of if"
      let (ct, τt, ut) ← infer dl gs m sc t
      let (ce, τe, ue) ← infer dl gs m sc e
      unify τt τe e.pos "the else branch of if (both branches have the same type)"
      sameUse "if" p ut ue "then" "else"
      let u ← joinUse uc ut
      pure (.cif cc ce ct p, τt, u)
  | m, sc, .qif c t e p => do
    needQ m p "qif"
    let (cc, τc, uc) ← infer dl gs m sc c
    unify .qubit τc c.pos "the control of qif"
    let (ct, τt, ut) ← infer dl gs m sc t
    let (ce, τe, ue) ← infer dl gs m sc e
    unify τt τe e.pos "the else branch of qif (both branches have the same type)"
    sameUse "qif" p ut ue "then" "else"
    let u ← joinUse uc ut
    match dl with
    | .lics => pure (.mux cc ct ce p, .seq τt .qubit, u)
    | .new => pure (.mux cc ce ct p, .seq τt .qubit, u)
    | .qcqc => pure (.qcqc cc ce ct p, .tensor .qubit τt, u)
  | m, sc, .embed t p =>
    match m with
    | .c => do
      let (ct, τ, u) ← infer dl gs .q sc t
      pure (.embed ct p, τ, u)
    | .q => infer dl gs .q sc t
  | m, sc, .post op t p => do
    needQ m p op.name
    let (ct, τ, u) ← infer dl gs m sc t
    let τ' ← postTy op τ p
    pure (.post op ct p, τ', u)
  | m, sc, .annot t a p => do
    let (ct, τ, u) ← infer dl gs m sc t
    let τa ← ofSTy m p a
    unify τa τ p "type annotation"
    pure (ct, τa, u)
  | m, sc, .whileL pat body p =>
    match m with
    | .q => failE .whileInQMode p fun _ =>
        "while is a C-mode construct and cannot be used inside embed { … }; bind the loop \
          outside first, e.g. let f = while … in embed { … f … }"
    | .c => do
      -- the state binder (a pattern binds through a hidden binder, as for λ)
      let τ ← (match pat with
        | .var _ ann q => annTy .c q ann
        | _ => freshMeta)
      let i ← freshId (patName pat) pat.pos τ
      let (cb, tb, ub) ←
        (match pat with
          | .var x _ _ => infer dl gs .c (⟨x, i, τ, .c⟩ :: sc) body
          | _ => bindPat .c pat (.var i τ [] pat.pos, τ, [(i, pat.pos)]) sc
              (fun sc' => infer dl gs .c sc' body))
      unify (.tensor .bit τ) tb body.pos
        "the body of while (it returns false ⊗ result to exit, or true ⊗ next state)"
      let ub ← removeBinder i ub
      -- the body runs again and again: it is closed except for the state
      match ub with
      | [] => pure (.whileC i τ cb p, .arr τ τ, [])
      | (j, q) :: _ => failE .whileCapture q fun s => s!"the body of while may use only its \
          state variable (and globals), but it uses {s.binderStr j}; a loop body is repeated, so \
          it cannot capture an outer linear variable: pass it through the state instead"

/-! ## Construction of intrinsic derivations -/

/-- A canonical context: binder ids with types, ids strictly decreasing. -/
abbrev VCtx := List (Nat × Ty)

/-- The underlying `Ctx`. -/
abbrev tys (Γ : VCtx) : Ctx := Γ.map Prod.snd

/-- An intrinsic derivation over a canonical context. -/
structure Built (m : Mode) where
  ctx : VCtx
  ty : Ty
  term : Term m (tys ctx) ty

/-- The construction monad. -/
abbrev BM := Except FrontendError

/-- An internal invariant failed (inference guarantees this does not happen). -/
def internal {α : Type} (p : Pos) (what : String) : BM α :=
  .error ⟨.internal, p, s!"internal elaboration error: {what}"⟩

/-- The merge of two canonical contexts, with its `Split`. -/
structure Merged (Γ₁ Γ₂ : VCtx) where
  ctx : VCtx
  split : Split (tys ctx) (tys Γ₁) (tys Γ₂)

/-- Merge `x :: xs` into `Γ₂`, given the merges of `xs` (nested structural recursion). -/
def mergeCons (x : Nat × Ty) (xs : VCtx) (rec : (Γ₂ : VCtx) → BM (Merged xs Γ₂)) :
    (Γ₂ : VCtx) → BM (Merged (x :: xs) Γ₂)
  | [] => .ok ⟨x :: xs, Split.allLeft _⟩
  | y :: ys =>
    if y.1 < x.1 then do
      let r ← rec (y :: ys)
      pure ⟨x :: r.ctx, .left r.split⟩
    else if x.1 < y.1 then do
      let r ← mergeCons x xs rec ys
      pure ⟨y :: r.ctx, .right r.split⟩
    else .error ⟨.linearDuplicate, ⟨0, 0⟩, s!"internal: binder #{x.1} occurs in two premises"⟩

/-- Merge two canonical contexts (`LinearDuplicate` if they share a binder). -/
def merge : (Γ₁ Γ₂ : VCtx) → BM (Merged Γ₁ Γ₂)
  | [], Γ₂ => .ok ⟨Γ₂, Split.allRight _⟩
  | x :: xs, Γ₂ => mergeCons x xs (merge xs) Γ₂

/-- A binder located in a context. -/
structure Extracted (Γ : VCtx) where
  ty : Ty
  rest : VCtx
  split : Split (tys Γ) [ty] (tys rest)

/-- Locate binder `i`. -/
def extract (i : Nat) : (Γ : VCtx) → Option (Extracted Γ)
  | [] => none
  | (j, a) :: Γ =>
    if j == i then some ⟨a, Γ, .left (Split.allRight _)⟩
    else (extract i Γ).map fun r => ⟨r.ty, (j, a) :: r.rest, .right r.split⟩

/-- A derivation whose context starts with a designated binder. -/
structure Front (m : Mode) (b : Ty) where
  ty : Ty
  rest : VCtx
  term : Term m (ty :: tys rest) b

/-- Bring binder `i` to the head (an `exch` is inserted only if it is not already there). -/
def toFront {m : Mode} {b : Ty} (i : Nat) : (Γ : VCtx) → Term m (tys Γ) b → Option (Front m b)
  | [], _ => none
  | (j, a) :: Γ, t =>
    if j == i then some ⟨a, Γ, t⟩
    else (extract i Γ).map fun r =>
      ⟨r.ty, (j, a) :: r.rest, .exch (Split.toFront (.right r.split)) t⟩

/-- A derivation whose context starts with two designated binders. -/
structure Front2 (m : Mode) (c : Ty) where
  a : Ty
  b : Ty
  rest : VCtx
  term : Term m (a :: b :: tys rest) c

/-- Bring binders `ia`, `ib` to the head, in this order. -/
def toFront2 {m : Mode} {c : Ty} (ia ib : Nat) (Γ : VCtx) (t : Term m (tys Γ) c) :
    Option (Front2 m c) :=
  match toFront ia Γ t with
  | none => none
  | some ⟨a, rest, t₁⟩ =>
    match rest, t₁ with
    | [], _ => none
    | (j, b) :: rest', t₁ =>
      if j == ib then some ⟨a, b, rest', t₁⟩
      else (extract ib rest').map fun r =>
        ⟨a, r.ty, (j, b) :: r.rest, .exch (.keep (Split.toFront (.right r.split))) t₁⟩

/-- Retype a derivation (types agree by inference). -/
def Built.coeTy {m : Mode} (b : Built m) (a : Ty) (p : Pos) : BM (Term m (tys b.ctx) a) :=
  match b with
  | ⟨_, a', t⟩ =>
    if h : a' = a then .ok (h ▸ t)
    else internal p s!"type {renderTy a'} where {renderTy a} was inferred"

/-- Reuse a derivation at a given context and type, if they agree. -/
def Built.coeTo {m : Mode} (b : Built m) (Γ : VCtx) (a : Ty) : Option (Term m (tys Γ) a) :=
  match b with
  | ⟨Γ', a', t⟩ => if h : Γ' = Γ ∧ a' = a then some (by obtain ⟨rfl, rfl⟩ := h; exact t) else none

/-- Gates are Bool-free. -/
theorem gate_arr_quantum (g : Gate) : (Ty.arr g.ty g.ty).quantum = true := by
  cases g <;> rfl

/-- A qubit variable is admitted in both modes. -/
theorem admits_qubit (m : Mode) : m.admits Q = true := by
  cases m <;> rfl

/-- A canonical context, printed with names. -/
def ctxStr (st : St) (Γ : VCtx) : String :=
  "{" ++ ", ".intercalate (Γ.map fun e => st.binderStr e.1) ++ "}"

/-- `mux` from its three built premises (arms must share the same ordered context). -/
def mkMux (st : St) (bc b₀ b₁ : Built .q) (p : Pos) : BM (Built .q) := do
  let tc ← bc.coeTy Q p
  match b₁.coeTo b₀.ctx b₀.ty with
  | some t₁ =>
    let r ← merge bc.ctx b₀.ctx
    pure ⟨r.ctx, .seq b₀.ty Q, .mux r.split tc b₀.term t₁⟩
  | none => .error ⟨.branchResourceMismatch, p, s!"the arms of qif must have the same context: \
      arm 0 uses {ctxStr st b₀.ctx}, arm 1 uses {ctxStr st b₁.ctx}"⟩

/-- `swap (await M)` for `M : P ◁ 2` with `P` first-order (dialect `qcqc`): `2 ⊗ P`. -/
def qcqcWrap (b : Built .q) (p : Pos) : BM (Built .q) :=
  match b with
  | ⟨Γ, .seq a c, t⟩ =>
    if h : a.fo = true then
      if hq : a.quantum = true ∧ c.quantum = true then
        .ok ⟨Γ, .tensor c a, .letPair (Split.allLeft _) (.awaitQ h t)
          (.pair (.right (.left .nil)) (.var c hq.2) (.var a hq.1))⟩
      else internal p "a Q-mode type with Bool"
    else .error ⟨.dialectError, p, s!"in the qcqc dialect (the QC-QC arXiv paper) qif must have a \
      first-order result, but its branches have type {renderTy a}; use #dialect new or \
      #dialect lics for higher-order qif"⟩
  | _ => internal p "qif of a non-◁ type"

/-- The BV structure operators, with the first-order side conditions of `await`/`expose`. -/
def postBuild (op : PostOp) (b : Built .q) (p : Pos) : BM (Built .q) :=
  match op, b with
  | .await, ⟨Γ, .seq a c, t⟩ =>
    if h : a.fo = true then .ok ⟨Γ, .tensor a c, .awaitQ h t⟩
    else .error ⟨.prematureAwait, p, s!"await needs a first-order left component, but it has \
      type {renderTy a}: a pending function cannot be awaited; apply it first, \
      e.g. let h ◁ q = … in (h x ◁ q) |> await"⟩
  | .expose, ⟨Γ, .arr a (.seq b c), t⟩ =>
    if h : c.fo = true then .ok ⟨Γ, .seq (.arr a b) c, .expose h t⟩
    else .error ⟨.prematureAwait, p, s!"expose needs a first-order tail, but the tail has type \
      {renderTy c}"⟩
  | .assocL, ⟨Γ, .seq (.seq a b) c, t⟩ => .ok ⟨Γ, .seq a (.seq b c), .assocL t⟩
  | .assocR, ⟨Γ, .seq a (.seq b c), t⟩ => .ok ⟨Γ, .seq (.seq a b) c, .assocR t⟩
  | .interch, ⟨Γ, .tensor (.seq a c) (.seq b d), t⟩ =>
    .ok ⟨Γ, .seq (.tensor a b) (.tensor c d), .interch t⟩
  | op, ⟨_, a, _⟩ => internal p s!"{op.name} applied to a term of type {renderTy a}"

/-- `embed`: every variable entering Q-mode and the result must be Bool-free. -/
def embedBuilt (st : St) (b : Built .q) (p : Pos) : BM (Built .c) :=
  if h₁ : (tys b.ctx).all Ty.quantum = true then
    if h₂ : b.ty.quantum = true then .ok ⟨b.ctx, b.ty, .embed h₁ h₂ b.term⟩
    else .error ⟨.boolInQMode, p, s!"the result of embed has type {renderTy b.ty}, which contains \
      Bool"⟩
  else .error ⟨.boolInQMode, p, s!"embed uses variables of a classical (Bool) type: \
    {ctxStr st (b.ctx.filter fun e => !e.2.quantum)}"⟩

/-- Construction (structural recursion on the core tree; `m` is the current mode). -/
def build (st : St) (G : List GDef) : (m : Mode) → Core → BM (Built m)
  | m, .var i τ x p =>
    match (zonk st.subst τ).toTy? with
    | none => .error ⟨.ambiguousType, p,
        if x.isEmpty then s!"cannot infer the type of the pattern bound at \
          {(st.binderPos i p).render}; annotate its variables, e.g. λ((a : Q) ⊗ (b : Q)). …"
        else s!"cannot infer the type of {st.binderStr i}; add a type annotation, \
          e.g. λ({identStr x} : Q). …"⟩
    | some a =>
      if h : m.admits a = true then .ok ⟨[(i, a)], a, .var a h⟩
      else .error ⟨.boolInQMode, p, s!"variable '{identStr x}' has type {renderTy a}, which \
        contains Bool, but it is used inside embed " ++ "{ … } (Q-mode is Bool-free)"⟩
  | _, .unit => .ok ⟨[], .one, .unit⟩
  | m, .lam i body => do
    let b ← build st G m body
    match toFront i b.ctx b.term with
    | some f => pure ⟨f.rest, .arr f.ty b.ty, .lam f.term⟩
    | none => .error ⟨.linearUnused, st.binderPos i ⟨0, 0⟩, s!"linear variable \
        {st.binderStr i} is never used"⟩
  | m, .app f x => do
    let bf ← build st G m f
    let bx ← build st G m x
    match bf with
    | ⟨Γ₁, .arr a b, tf⟩ => do
      let tx ← bx.coeTy a ⟨0, 0⟩
      let r ← merge Γ₁ bx.ctx
      pure ⟨r.ctx, b, .app r.split tf tx⟩
    | ⟨_, a, _⟩ => internal ⟨0, 0⟩ s!"application of a term of type {renderTy a}"
  | m, .pair a b => do
    let ba ← build st G m a
    let bb ← build st G m b
    let r ← merge ba.ctx bb.ctx
    pure ⟨r.ctx, .tensor ba.ty bb.ty, .pair r.split ba.term bb.term⟩
  | m, .letUnit t u => do
    let bt ← build st G m t
    let bu ← build st G m u
    let tt ← bt.coeTy .one ⟨0, 0⟩
    let r ← merge bt.ctx bu.ctx
    pure ⟨r.ctx, bu.ty, .letUnit r.split tt bu.term⟩
  | m, .letPair ia ib t u => do
    let bt ← build st G m t
    let bu ← build st G m u
    match toFront2 ia ib bu.ctx bu.term with
    | some f => do
      let tt ← bt.coeTy (.tensor f.a f.b) ⟨0, 0⟩
      let r ← merge bt.ctx f.rest
      pure ⟨r.ctx, bu.ty, .letPair r.split tt f.term⟩
    | none => .error ⟨.linearUnused, st.binderPos ia ⟨0, 0⟩, s!"a component of the pattern \
        binding {st.binderStr ia} and {st.binderStr ib} is never used"⟩
  | .q, .gate g => .ok ⟨[], .arr g.ty g.ty, .gate g⟩
  | .c, .gate g => .ok ⟨[], .arr g.ty g.ty, .embed rfl (gate_arr_quantum g) (.gate g)⟩
  | m, .inj n N =>
    if h : n ≤ N then
      match m with
      | .q => .ok ⟨[], _, .inj n N h⟩
      | .c => .ok ⟨[], _, .embed rfl rfl (.inj n N h)⟩
    else internal ⟨0, 0⟩ "inj bounds"
  | m, .idQ => .ok ⟨[], .arr Q Q, .lam (.var Q (admits_qubit m))⟩
  | .c, .ket b => .ok ⟨[], Q, .ket b⟩
  | .q, .ket false => .ok ⟨[], Q, Dilate.zeroQ⟩
  | .q, .ket true => .ok ⟨[], Q, .app .nil (.gate .x) Dilate.zeroQ⟩
  | .q, .seq a b => do
    let ba ← build st G .q a
    let bb ← build st G .q b
    let r ← merge ba.ctx bb.ctx
    pure ⟨r.ctx, .seq ba.ty bb.ty, .seq r.split ba.term bb.term⟩
  | .q, .letSeq ih iq t u₁ u₂ => do
    let bt ← build st G .q t
    let b₁ ← build st G .q u₁
    let b₂ ← build st G .q u₂
    match toFront ih b₁.ctx b₁.term, toFront iq b₂.ctx b₂.term with
    | some f₁, some f₂ => do
      let tt ← bt.coeTy (.seq f₁.ty f₂.ty) ⟨0, 0⟩
      let r' ← merge f₁.rest f₂.rest
      let r ← merge bt.ctx r'.ctx
      pure ⟨r.ctx, .seq b₁.ty b₂.ty, .letSeq r.split r'.split tt f₁.term f₂.term⟩
    | _, _ => .error ⟨.seqBinderMisuse, st.binderPos ih ⟨0, 0⟩, s!"let {st.binderStr ih} ◁ \
        {st.binderStr iq}: each binder must be used in its own component"⟩
  | .q, .post op t p => do
    let bt ← build st G .q t
    postBuild op bt p
  | .q, .mux c a₀ a₁ p => do
    let bc ← build st G .q c
    let b₀ ← build st G .q a₀
    let b₁ ← build st G .q a₁
    mkMux st bc b₀ b₁ p
  | .q, .qcqc c a₀ a₁ p => do
    let bc ← build st G .q c
    let b₀ ← build st G .q a₀
    let b₁ ← build st G .q a₁
    let bm ← mkMux st bc b₀ b₁ p
    qcqcWrap bm p
  | .c, .embed t p => do
    let b ← build st G .q t
    embedBuilt st b p
  | .q, .embed t _ => build st G .q t
  | .c, .meas => .ok ⟨[], .arr Q .bit, .meas⟩
  | .c, .bconst b => .ok ⟨[], .bit, .bconst b⟩
  | .c, .cif c a₀ a₁ p => do
    let bc ← build st G .c c
    let b₀ ← build st G .c a₀
    let b₁ ← build st G .c a₁
    let tc ← bc.coeTy .bit p
    match b₁.coeTo b₀.ctx b₀.ty with
    | none => .error ⟨.branchResourceMismatch, p, s!"the branches of if must have the same \
        context: else uses {ctxStr st b₀.ctx}, then uses {ctxStr st b₁.ctx}"⟩
    | some t₁ =>
      if h : b₀.ty.fo = true then do
        let r ← merge bc.ctx b₀.ctx
        pure ⟨r.ctx, b₀.ty, .cif h r.split tc b₀.term t₁⟩
      else .error ⟨.higherOrderCif, p, s!"the classical if must have a first-order result \
        (QC-QC arXiv paper), but its branches have type {renderTy b₀.ty}; use qif inside \
        embed " ++ "{ … } for higher-order control"⟩
  | .c, .glob g =>
    match G[g]? with
    | some d => .ok ⟨[], d.ty, .glob d.name d.body⟩
    | none => internal ⟨0, 0⟩ s!"unknown global #{g}"
  | .c, .whileC i τ body p => do
    match (zonk st.subst τ).toTy? with
    | none => .error ⟨.ambiguousType, p, s!"cannot infer the state type of this while; annotate \
        its binder, e.g. while (x : Q) => …"⟩
    | some X =>
      if hfo : X.fo = true then
        if Dilate.slotShape X then do
          let bb ← build st G .c body
          match bb.coeTo [(i, X)] (.tensor .bit X) with
          | some t => pure ⟨[], .arr X X, .cwhile 0 hfo t⟩
          | none => internal p "the body of while is not over its state"
        else .error ⟨.higherOrderWhile, p, s!"the state of while must be first-order data (built \
          from I, Bool, Q, qreg k and ⊗), but it has type {renderTy X}"⟩
      else .error ⟨.higherOrderWhile, p, s!"the state of while must be first-order \
        (while-progress rule (1): x : X with X first-order), but it has type {renderTy X}; a loop \
        cannot iterate a function"⟩
  | .c, _ => internal ⟨0, 0⟩ "a Q-mode construct in C-mode"
  | .q, _ => internal ⟨0, 0⟩ "a C-mode construct in Q-mode"

/-! ## Programs -/

/-- Elaborate one closed definition (C-mode) against the previous ones. -/
def elabDef (dl : Dialect) (G : List GDef) (gs : List (Ident × Ty)) (d : SDef) : BM GDef := do
  let act : EM Core := do
    let (c, τ, _) ← infer dl gs .c [] d.body
    match d.ty with
    | some a => do
      let τa ← ofSTy .c d.pos a
      unify τa τ d.pos s!"the declared type of '{identStr d.name}'"
    | none => pure ()
    pure c
  let (c, st) ← act.run St.init
  let b ← build st G .c c
  match b with
  | ⟨[], a, t⟩ => pure ⟨identStr d.name, a, t⟩
  | _ => internal d.pos s!"definition '{identStr d.name}' is not closed"

/-- Elaborate the definitions in order (each may use the previous ones). -/
def elabDefs (dl : Dialect) : List SDef → List GDef → List (Ident × Ty) →
    BM (List GDef × List (Ident × Ty))
  | [], G, gs => .ok (G, gs)
  | d :: ds, G, gs =>
    if gs.any (·.1 == d.name) then
      .error ⟨.duplicateDef, d.pos, s!"'{identStr d.name}' is defined twice"⟩
    else do
      let g ← elabDef dl G gs d
      elabDefs dl ds (G ++ [g]) (gs ++ [(d.name, g.ty)])

/-- `main`. -/
def mainIdent : Ident := [109, 97, 105, 110]

/-- Elaborate a parsed program: all definitions become `globals`; `def main` is the entry. -/
def elabParsed (dialect? : Option Dialect) (sp : SProgram) : BM Program := do
  let dl := dialect?.getD (sp.dialect.getD .new)
  let (G, gs) ← elabDefs dl sp.defs [] []
  match findGlobal mainIdent gs 0 with
  | some (i, _) =>
    match G[i]? with
    | some d => pure { globals := G, ctx := [], ty := d.ty, main := d.body }
    | none => internal ⟨1, 1⟩ "main"
  | none => .error ⟨.noMain, ⟨1, 1⟩, "the program has no `def main`"⟩

/-- Parse and elaborate, with structured errors.  `dialect? = none`: the file's `#dialect`
directive, else `new`. -/
def elabCore (dialect? : Option Dialect) (src : String) : Except FrontendError Program := do
  elabParsed dialect? (← parseSource src)

/-- Parse + elaborate a source file. `dialect? = none` means: use the file's `#dialect`
directive, else `new`.  Errors are rendered as `line:col: Kind: message`. -/
def elabProgram (dialect? : Option Dialect) (src : String) : Except String Program :=
  match elabCore dialect? src with
  | .ok p => .ok p
  | .error e => .error e.render

end Qif.Frontend
