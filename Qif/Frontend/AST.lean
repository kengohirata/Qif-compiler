import Qif.Syntax

/-!
# Frontend: dialects, tokens, surface syntax and errors (`docs/architecture-plan.md` §10)

The frontend is a total pipeline of structurally recursive (or fuelled) Lean functions

`String --bytes/UTF-8--> code points --Lexer--> tokens --Parser--> STerm --Elab--> Term m Γ a`,

so that the kernel can run it on string literals (`decide +kernel`; no compiled code is trusted).

**Kernel-friendliness.**  `String` is a UTF-8 `ByteArray`; the kernel reads the bytes of a
literal quickly, but `String.toList` is slow there.  Hence the lexer decodes the UTF-8 bytes
itself, identifiers are lists of code points (`Ident := List Nat`), and keywords are compared as
code-point lists.  Strings are built only for error messages and for `glob` names, which the
compiler never inspects (the kernel never evaluates them on the success path).
-/

namespace Qif.Frontend

open Qif

/-! ## Dialects -/

/-- The source dialect of `qif c then t else e`.  It decides the `mux` arm order (never the
types): `lics` ↦ `mux c t e`, `new` ↦ `mux c e t`, `qcqc` (the QC-QC arXiv paper, first-order
only) ↦ `swap (await (mux c e t)) : 2 ⊗ P`. -/
inductive Dialect where
  | new | qcqc | lics
  deriving DecidableEq, Repr

namespace Dialect

/-- Parse a dialect name (`new`, `qcqc`, `lics`). -/
def ofString? : String → Option Dialect
  | "new" => some .new
  | "qcqc" => some .qcqc
  | "lics" => some .lics
  | _ => none

/-- The name of a dialect. -/
def name : Dialect → String
  | .new => "new"
  | .qcqc => "qcqc"
  | .lics => "lics"

end Dialect

/-! ## Positions and identifiers -/

/-- A source position: 1-based line and column (columns count code points). -/
structure Pos where
  line : Nat
  col : Nat
  deriving DecidableEq, Repr, Inhabited

/-- `line:col`. -/
def Pos.render (p : Pos) : String := s!"{p.line}:{p.col}"

/-- Identifiers are lists of Unicode code points. -/
abbrev Ident := List Nat

/-- An identifier as a string. -/
def identStr (x : Ident) : String := String.ofList (x.map Char.ofNat)

/-! ## Tokens -/

/-- Reserved words. -/
inductive Kw where
  | def_ | let_ | in_ | if_ | then_ | else_ | qif | embed | meas | true_ | false_ | fun_
  | await | expose | assocL | assocR | interch | inj | while_
  deriving DecidableEq, Repr

/-- The spelling of a keyword. -/
def Kw.spelling : Kw → String
  | .def_ => "def" | .let_ => "let" | .in_ => "in" | .if_ => "if" | .then_ => "then"
  | .else_ => "else" | .qif => "qif" | .embed => "embed" | .meas => "meas" | .true_ => "true"
  | .false_ => "false" | .fun_ => "fun" | .await => "await" | .expose => "expose"
  | .assocL => "assocL" | .assocR => "assocR" | .interch => "interch" | .inj => "inj"
  | .while_ => "while"

/-- Keyword table, as code points (checked against `Kw.spelling` by `#guard` below). -/
def keywords : List (Ident × Kw) :=
  [([100, 101, 102], .def_),                        -- def
   ([108, 101, 116], .let_),                        -- let
   ([105, 110], .in_),                              -- in
   ([105, 102], .if_),                              -- if
   ([116, 104, 101, 110], .then_),                  -- then
   ([101, 108, 115, 101], .else_),                  -- else
   ([113, 105, 102], .qif),                         -- qif
   ([101, 109, 98, 101, 100], .embed),              -- embed
   ([109, 101, 97, 115], .meas),                    -- meas
   ([116, 114, 117, 101], .true_),                  -- true
   ([102, 97, 108, 115, 101], .false_),             -- false
   ([102, 117, 110], .fun_),                        -- fun
   ([97, 119, 97, 105, 116], .await),               -- await
   ([101, 120, 112, 111, 115, 101], .expose),       -- expose
   ([97, 115, 115, 111, 99, 76], .assocL),          -- assocL
   ([97, 115, 115, 111, 99, 82], .assocR),          -- assocR
   ([105, 110, 116, 101, 114, 99, 104], .interch),  -- interch
   ([105, 110, 106], .inj),                         -- inj
   ([119, 104, 105, 108, 101], .while_)]            -- while

#guard keywords.all fun e => e.1 == e.2.spelling.toList.map Char.toNat

/-- Keyword lookup. -/
def keyword? (x : Ident) : Option Kw := keywords.lookup x

/-- Punctuation (Unicode with ASCII alternatives). -/
inductive Sym where
  /-- `(` -/ | lparen
  /-- `)` -/ | rparen
  /-- `{` -/ | lbrace
  /-- `}` -/ | rbrace
  /-- `.` -/ | dot
  /-- `=` -/ | eq
  /-- `:` -/ | colon
  /-- `⊗` or `*` -/ | tensor
  /-- `◁` or `<|` -/ | seqT
  /-- `⊸` or `-o` -/ | lolli
  /-- `|>` -/ | pipe
  /-- `λ` or `\` (also the keyword `fun`) -/ | lam
  /-- `=>` (alternative to `.` after binders) -/ | darrow
  deriving DecidableEq, Repr

/-- The spelling of a symbol. -/
def Sym.spelling : Sym → String
  | .lparen => "(" | .rparen => ")" | .lbrace => "{" | .rbrace => "}" | .dot => "."
  | .eq => "=" | .colon => ":" | .tensor => "⊗" | .seqT => "◁" | .lolli => "⊸" | .pipe => "|>"
  | .lam => "λ" | .darrow => "=>"

/-- Tokens. -/
inductive Tok where
  | ident (x : Ident)
  | nat (n : Nat)
  | kw (k : Kw)
  | sym (s : Sym)
  /-- `|0⟩`/`|0>` (`false`) and `|1⟩`/`|1>` (`true`). -/
  | ket (b : Bool)
  /-- `#name`, e.g. `#dialect`. -/
  | directive (x : Ident)
  | eof
  deriving DecidableEq, Repr

/-- A token for error messages. -/
def Tok.render : Tok → String
  | .ident x => s!"identifier '{identStr x}'"
  | .nat n => s!"number {n}"
  | .kw k => s!"'{k.spelling}'"
  | .sym s => s!"'{s.spelling}'"
  | .ket b => if b then "'|1⟩'" else "'|0⟩'"
  | .directive x => s!"'#{identStr x}'"
  | .eof => "end of input"

/-- A token with its position. -/
structure PTok where
  tok : Tok
  pos : Pos
  deriving Repr

/-! ## Surface syntax -/

/-- Surface types: `Q | Bool | I | qreg k | A ⊗ B | A ◁ B | A ⊸ B` (`qreg k`: a register of `k`
qubits, `Q = qreg 1`). -/
inductive STy where
  | q | bool | unit
  | qreg (k : Nat)
  | tensor (a b : STy)
  | seq (a b : STy)
  | arr (a b : STy)
  deriving Repr, Inhabited

/-- Postfix (`t |> op`) and prefix (`op t`) BV structure operators. -/
inductive PostOp where
  | await | expose | assocL | assocR | interch
  deriving DecidableEq, Repr

/-- The name of a structure operator. -/
def PostOp.name : PostOp → String
  | .await => "await" | .expose => "expose" | .assocL => "assocL" | .assocR => "assocR"
  | .interch => "interch"

/-- Binding patterns: `x`, `(x : A)`, `()`, `(p ⊗ q)` (nested). -/
inductive Pat where
  | var (x : Ident) (ty : Option STy) (pos : Pos)
  | unit (pos : Pos)
  | pair (p q : Pat) (pos : Pos)
  deriving Repr, Inhabited

/-- Position of a pattern. -/
def Pat.pos : Pat → Pos
  | .var _ _ p | .unit p | .pair _ _ p => p

/-- Surface terms (names unresolved; gates, `I` and globals are identifiers). -/
inductive STerm where
  | var (x : Ident) (pos : Pos)
  | unit (pos : Pos)
  | bconst (b : Bool) (pos : Pos)
  | ket (b : Bool) (pos : Pos)
  | meas (pos : Pos)
  /-- `inj k K`: zero extension of a `k`-qubit register into `K` qubits. -/
  | inj (k K : Nat) (pos : Pos)
  | lam (p : Pat) (body : STerm) (pos : Pos)
  | app (f x : STerm) (pos : Pos)
  | pair (a b : STerm) (pos : Pos)
  | seq (a b : STerm) (pos : Pos)
  | letIn (p : Pat) (t u : STerm) (pos : Pos)
  /-- `let h ◁ q = t in u`; the body `u` must be a `◁`-pair. -/
  | letSeq (h : Ident) (hpos : Pos) (q : Ident) (qpos : Pos) (t u : STerm) (pos : Pos)
  /-- Classical `if c then t else e`. -/
  | cif (c t e : STerm) (pos : Pos)
  /-- Quantum `qif c then t else e`. -/
  | qif (c t e : STerm) (pos : Pos)
  | embed (t : STerm) (pos : Pos)
  | post (op : PostOp) (t : STerm) (pos : Pos)
  | annot (t : STerm) (ty : STy) (pos : Pos)
  /-- Measured iteration `while x => S` / `while (x : X) => S` (`docs/while-progress.tex`
  rule (1)): `S : Bool ⊗ X`; `false` exits with the state, `true` runs `S` again. -/
  | whileL (p : Pat) (body : STerm) (pos : Pos)
  deriving Repr, Inhabited

/-- Position of a surface term. -/
def STerm.pos : STerm → Pos
  | .var _ p | .unit p | .bconst _ p | .ket _ p | .meas p | .inj _ _ p | .lam _ _ p
  | .app _ _ p | .pair _ _ p | .seq _ _ p | .letIn _ _ _ p | .letSeq _ _ _ _ _ _ p
  | .cif _ _ _ p | .qif _ _ _ p | .embed _ p | .post _ _ p | .annot _ _ p | .whileL _ _ p => p

/-- `def name (: type)? = body`. -/
structure SDef where
  name : Ident
  pos : Pos
  ty : Option STy
  body : STerm
  deriving Repr

/-- A parsed source file. -/
structure SProgram where
  dialect : Option Dialect
  defs : List SDef
  deriving Repr

/-! ## Errors -/

/-- Error kinds (`docs/architecture-plan.md` §10.2 item 5, plus a few frontend-specific ones). -/
inductive ErrKind where
  | parseError | unboundVar | linearUnused | linearDuplicate | branchResourceMismatch
  | prematureAwait | boolInQMode | measInQMode | globalInQMode | qOnlyInCMode | higherOrderCif
  | seqBinderMisuse | typeMismatch | ambiguousType | dialectError | duplicateDef | noMain
  | higherOrderWhile | whileInQMode | whileCapture
  | internal
  deriving DecidableEq, Repr

/-- The printed name of an error kind. -/
def ErrKind.name : ErrKind → String
  | .parseError => "ParseError"
  | .unboundVar => "UnboundVar"
  | .linearUnused => "LinearUnused"
  | .linearDuplicate => "LinearDuplicate"
  | .branchResourceMismatch => "BranchResourceMismatch"
  | .prematureAwait => "PrematureAwait"
  | .boolInQMode => "BoolInQMode"
  | .measInQMode => "MeasInQMode"
  | .globalInQMode => "GlobalInQMode"
  | .qOnlyInCMode => "QOnlyInCMode"
  | .higherOrderCif => "HigherOrderCif"
  | .seqBinderMisuse => "SeqBinderMisuse"
  | .typeMismatch => "TypeMismatch"
  | .ambiguousType => "AmbiguousType"
  | .dialectError => "DialectError"
  | .duplicateDef => "DuplicateDef"
  | .noMain => "NoMain"
  | .higherOrderWhile => "HigherOrderWhile"
  | .whileInQMode => "WhileInQMode"
  | .whileCapture => "WhileCapture"
  | .internal => "InternalError"

/-- A frontend error: kind, position and an explanation. -/
structure FrontendError where
  kind : ErrKind
  pos : Pos
  msg : String

/-- `line:col: Kind: message`. -/
def FrontendError.render (e : FrontendError) : String :=
  s!"{e.pos.render}: {e.kind.name}: {e.msg}"

instance : ToString FrontendError := ⟨FrontendError.render⟩

/-- The error kind of a result, if it failed. -/
def errKind? {α : Type} : Except FrontendError α → Option ErrKind
  | .error e => some e.kind
  | .ok _ => none

/-! ## Printing core types -/

/-- Parenthesise when `b`. -/
def parenIf (b : Bool) (s : String) : String := if b then "(" ++ s ++ ")" else s

/-- Render a core type at a precedence level (`0`: top or right of `⊸`; `1`: right of `⊗`/`◁`;
`2`: left operand).  `⊗` and `◁` are right-associative and bind tighter than `⊸`. -/
def renderTyP : Nat → Ty → String
  | _, .one => "I"
  | _, .bit => "Bool"
  | _, .qreg k => if k = 1 then "Q" else s!"qreg {k}"
  | p, .tensor a b => parenIf (2 ≤ p) s!"{renderTyP 2 a} ⊗ {renderTyP 1 b}"
  | p, .seq a b => parenIf (2 ≤ p) s!"{renderTyP 2 a} ◁ {renderTyP 1 b}"
  | p, .arr a b => parenIf (1 ≤ p) s!"{renderTyP 2 a} ⊸ {renderTyP 0 b}"

/-- Render a core type. -/
def renderTy (a : Ty) : String := renderTyP 0 a

end Qif.Frontend
