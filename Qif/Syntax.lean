import Qif.Circuit.Gate

/-!
# Intrinsically typed syntax (`docs/architecture-plan.md` §5)

`Term m Γ a` is a derivation of `Γ ⊢_m a`.  Variables are positions of the ordered context
`Γ`; every rule with several premises records with a `Split` (data, in `Type`) exactly which
positions go to which premise, and `Exchange` (data, in `Type`) is an explicit permutation, so
exchanging two variables of equal type is still observable.

* **Q-mode** (`Mode.q`) is the pure LICS language over qubits and finite qubit registers
  (`docs/seq-progress.tex` p. 2): linear λ, tensors, the BV `seq` connective with `letSeq`,
  `awaitQ`, `expose`, both associators (no positional restriction) and interchange, named
  forward gates, zero-extension injections `inj`, first-order register regroupings `cast` and
  coherent control `mux`.
* **C-mode** (`Mode.c`) adds the QC-QC arXiv paper's measurement, classical `Bool` (`bconst`), classical `cif`,
  environment basis states (`ket`), closed global instantiation (`glob`) and `embed` of
  Q-terms, and the measured loop `cwhile` of `docs/while-progress.tex` (rule (1):
  `Γ; x : X ⊢_C S : Bool ⊗ X`, `X` first-order, gives `Γ; ∅ ⊢_C while(x. S) : X ⊸ X`).
  A loop is C-only: a `while`-bound channel enters Q-mode as an ordinary linear variable, e.g.
  `let f = while … in embed { qif c then … f … else … f … }`.
-/

namespace Qif

inductive Mode where
  | q | c
  deriving DecidableEq, Repr

inductive Ty where
  | one | bit
  /-- A register of `k` qubits (dimension `2ᵏ`, big-endian). Registers are expanded into bits
  by the compiler (`seq-progress.tex` p. 2). -/
  | qreg (k : Nat)
  | tensor (a b : Ty)
  | seq (a b : Ty)
  | arr (a b : Ty)
  deriving DecidableEq, Repr

/-- A qubit. -/
abbrev Q : Ty := .qreg 1
/-- An environment sink `2 ⊸ I`: no positive port, one negative port (a physical output). -/
abbrev sink : Ty := .arr Q .one
abbrev Ctx := List Ty

/-- No `Bool` occurs. -/
def Ty.quantum : Ty → Bool
  | .bit => false
  | .tensor a b | .seq a b | .arr a b => a.quantum && b.quantum
  | _ => true

/-- No `⊸` occurs. -/
def Ty.fo : Ty → Bool
  | .arr _ _ => false
  | .tensor a b | .seq a b => a.fo && b.fo
  | _ => true

/-- Replace `Bool` by a qubit (syntactic dilation of types). -/
def Ty.eraseBit : Ty → Ty
  | .bit => Q
  | .tensor a b => .tensor a.eraseBit b.eraseBit
  | .seq a b => .seq a.eraseBit b.eraseBit
  | .arr a b => .arr a.eraseBit b.eraseBit
  | t => t

/-- Normal form used by casts: `I ≅ qreg 0` and `qreg n ⊗ qreg m ≅ qreg (n + m)`.
Casts are the big-endian regroupings of qubit registers (the identity on the bit list). -/
def Ty.norm : Ty → Ty
  | .one => .qreg 0
  | .bit => .bit
  | .qreg k => .qreg k
  | .tensor a b =>
    match a.norm, b.norm with
    | .qreg n, .qreg m => .qreg (n + m)
    | a', b' => .tensor a' b'
  | .seq a b => .seq a.norm b.norm
  | .arr a b => .arr a.norm b.norm

/-- Which types a mode admits as variables. -/
def Mode.admits : Mode → Ty → Bool
  | .q, a => a.quantum
  | .c, _ => true

/-- First-order and quantum: the types of named gates, regroupings and injections. -/
def Ty.qfo (a : Ty) : Bool := a.quantum && a.fo

theorem Ty.quantum_eraseBit : (a : Ty) → a.eraseBit.quantum = true
  | .one | .bit | .qreg _ => rfl
  | .tensor a b | .seq a b | .arr a b => by
    simp [Ty.eraseBit, Ty.quantum, quantum_eraseBit a, quantum_eraseBit b]

theorem Ty.fo_eraseBit : (a : Ty) → a.eraseBit.fo = a.fo
  | .one | .bit | .qreg _ => rfl
  | .tensor a b | .seq a b => by simp [Ty.eraseBit, Ty.fo, fo_eraseBit a, fo_eraseBit b]
  | .arr _ _ => rfl

theorem Ty.eraseBit_of_quantum : (a : Ty) → a.quantum = true → a.eraseBit = a
  | .one, _ | .qreg _, _ => rfl
  | .tensor a b, h | .seq a b, h | .arr a b, h => by
    simp only [Ty.quantum, Bool.and_eq_true] at h
    simp [Ty.eraseBit, eraseBit_of_quantum a h.1, eraseBit_of_quantum b h.2]

theorem Ctx.map_eraseBit_of_all : (Γ : Ctx) → Γ.all Ty.quantum = true → Γ.map Ty.eraseBit = Γ
  | [], _ => rfl
  | a :: Γ, h => by
    simp only [List.all_cons, Bool.and_eq_true] at h
    simp [Ty.eraseBit_of_quantum a h.1, map_eraseBit_of_all Γ h.2]

/-! ## Context splitting and exchange (both data) -/

/-- `Split Γ Γ₁ Γ₂`: `Γ` is an order-preserving interleaving of `Γ₁` and `Γ₂`. -/
inductive Split : Ctx → Ctx → Ctx → Type where
  | nil : Split [] [] []
  | left : Split Γ Γ₁ Γ₂ → Split (a :: Γ) (a :: Γ₁) Γ₂
  | right : Split Γ Γ₁ Γ₂ → Split (a :: Γ) Γ₁ (a :: Γ₂)

/-- Exchange as data: even exchanging two equal types matters. -/
inductive Exchange : Ctx → Ctx → Type where
  | refl : Exchange Γ Γ
  | swap : Exchange (a :: b :: Γ) (b :: a :: Γ)
  | keep : Exchange Γ Δ → Exchange (a :: Γ) (a :: Δ)
  | comp : Exchange Γ Δ → Exchange Δ Θ → Exchange Γ Θ

namespace Split

/-- Everything to the left. -/
def allLeft : (Γ : Ctx) → Split Γ Γ []
  | [] => nil
  | _ :: Γ => left (allLeft Γ)

/-- Everything to the right. -/
def allRight : (Γ : Ctx) → Split Γ [] Γ
  | [] => nil
  | _ :: Γ => right (allRight Γ)

/-- The canonical split of a concatenation. -/
def cat : (Γ₁ Γ₂ : Ctx) → Split (Γ₁ ++ Γ₂) Γ₁ Γ₂
  | [], Γ₂ => allRight Γ₂
  | _ :: Γ₁, Γ₂ => left (cat Γ₁ Γ₂)

/-- Blockwise concatenation of splits. -/
def append : Split Γ Γ₁ Γ₂ → Split Δ Δ₁ Δ₂ → Split (Γ ++ Δ) (Γ₁ ++ Δ₁) (Γ₂ ++ Δ₂)
  | nil, t => t
  | left s, t => left (append s t)
  | right s, t => right (append s t)

/-- Swap the two sides. -/
def comm : Split Γ Γ₁ Γ₂ → Split Γ Γ₂ Γ₁
  | nil => nil
  | left s => right (comm s)
  | right s => left (comm s)

/-- Apply a type map to all three contexts. -/
def map (f : Ty → Ty) : Split Γ Γ₁ Γ₂ → Split (Γ.map f) (Γ₁.map f) (Γ₂.map f)
  | nil => nil
  | left s => left (map f s)
  | right s => right (map f s)

/-- Transport along equalities of the three contexts. -/
def cast {Γ Γ₁ Γ₂ Γ' Γ₁' Γ₂' : Ctx} (h : Γ = Γ') (h₁ : Γ₁ = Γ₁') (h₂ : Γ₂ = Γ₂')
    (s : Split Γ Γ₁ Γ₂) : Split Γ' Γ₁' Γ₂' :=
  h ▸ h₁ ▸ h₂ ▸ s

/-- A split with an empty left side is the identity. -/
theorem eq_of_nilLeft : Split Γ [] Γ₂ → Γ₂ = Γ
  | nil => rfl
  | right s => by rw [eq_of_nilLeft s]

/-- A split with an empty right side is the identity. -/
theorem eq_of_nilRight : Split Γ Γ₁ [] → Γ₁ = Γ
  | nil => rfl
  | left s => by rw [eq_of_nilRight s]

/-- Concatenate a list of blocks, each sent wholesale to the left (`true`) or right. -/
def blocks : (bs : List (Ctx × Bool)) →
    Split (bs.flatMap Prod.fst) ((bs.filter (·.2)).flatMap Prod.fst)
      ((bs.filter (!·.2)).flatMap Prod.fst)
  | [] => nil
  | (Γ, true) :: bs => append (allLeft Γ) (blocks bs)
  | (Γ, false) :: bs => append (allRight Γ) (blocks bs)

end Split

/-- The type a gate acts on: its positive ports are exactly `g.ports`. -/
def Gate.ty : Gate → Ty
  | .x | .y | .z | .h | .s | .sdg | .t | .tdg => Q
  | .cx | .cz | .swap => .tensor Q Q
  | .ccx => .tensor Q (.tensor Q Q)
  | .call _ k => .qreg k

theorem Gate.qfo_ty (g : Gate) : g.ty.qfo = true := by cases g <;> rfl

namespace Exchange

/-- Apply a type map. -/
def map (f : Ty → Ty) : Exchange Γ Δ → Exchange (Γ.map f) (Δ.map f)
  | refl => refl
  | swap => swap
  | keep e => keep (map f e)
  | comp e₁ e₂ => comp (map f e₁) (map f e₂)

/-- Extend by a common suffix. -/
def appendRight (E : Ctx) : Exchange Γ Δ → Exchange (Γ ++ E) (Δ ++ E)
  | refl => refl
  | swap => swap
  | keep e => keep (appendRight E e)
  | comp e₁ e₂ => comp (appendRight E e₁) (appendRight E e₂)

end Exchange

/-! ## Terms -/

/-- Derivations. Context positions identify linear resources; `lam` binds position 0. -/
inductive Term : Mode → Ctx → Ty → Type where
  -- mode-polymorphic structure
  | var {m : Mode} (a : Ty) (h : m.admits a = true) : Term m [a] a
  | unit {m : Mode} : Term m [] .one
  | exch {m : Mode} : Exchange Γ Δ → Term m Γ a → Term m Δ a
  | lam {m : Mode} : Term m (a :: Γ) b → Term m Γ (.arr a b)
  | app {m : Mode} : Split Γ Γ₁ Γ₂ → Term m Γ₁ (.arr a b) → Term m Γ₂ a → Term m Γ b
  | pair {m : Mode} : Split Γ Γ₁ Γ₂ → Term m Γ₁ a → Term m Γ₂ b → Term m Γ (.tensor a b)
  | letUnit {m : Mode} : Split Γ Γ₁ Γ₂ → Term m Γ₁ .one → Term m Γ₂ c → Term m Γ c
  | letPair {m : Mode} : Split Γ Γ₁ Γ₂ → Term m Γ₁ (.tensor a b) → Term m (a :: b :: Γ₂) c →
      Term m Γ c
  -- Q only: LICS primitives and BV structure
  /-- A named forward gate (an uninterpreted symbol admitting controlled execution). -/
  | gate (g : Gate) : Term .q [] (.arr g.ty g.ty)
  /-- Zero extension `|i⟩ ↦ |0…0 i⟩` of a `k`-qubit register into `K ≥ k` qubits. -/
  | inj (k K : Nat) (h : k ≤ K) : Term .q [] (.arr (.qreg k) (.qreg K))
  /-- A regrouping of qubit registers between first-order types with the same normal form.
  Higher-type regroupings are derived forms (`seq-progress.tex` p. 2). -/
  | cast (a b : Ty) (h : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true) :
      Term .q [] (.arr a b)
  | seq : Split Γ Γ₁ Γ₂ → Term .q Γ₁ a → Term .q Γ₂ b → Term .q Γ (.seq a b)
  | letSeq : Split Γ Γ₁ Γ₂ → Split Γ₂ Δ Θ → Term .q Γ₁ (.seq a b) →
      Term .q (a :: Δ) c → Term .q (b :: Θ) d → Term .q Γ (.seq c d)
  | awaitQ : a.fo = true → Term .q Γ (.seq a b) → Term .q Γ (.tensor a b)
  | expose : c.fo = true → Term .q Γ (.arr a (.seq b c)) → Term .q Γ (.seq (.arr a b) c)
  | assocL : Term .q Γ (.seq (.seq a b) c) → Term .q Γ (.seq a (.seq b c))
  | assocR : Term .q Γ (.seq a (.seq b c)) → Term .q Γ (.seq (.seq a b) c)
  | interch : Term .q Γ (.tensor (.seq a c) (.seq b d)) → Term .q Γ (.seq (.tensor a b) (.tensor c d))
  /-- Coherent control: arm 0, arm 1; both arms receive the very same ordered context. -/
  | mux : Split Γ Γ₀ Δ → Term .q Γ₀ Q → Term .q Δ a → Term .q Δ a → Term .q Γ (.seq a Q)
  -- C only: QC-QC (arXiv paper)
  | embed : Γ.all Ty.quantum = true → a.quantum = true → Term .q Γ a → Term .c Γ a
  | meas : Term .c [] (.arr Q .bit)
  /-- Classical constant `false`/`true`. -/
  | bconst (b : Bool) : Term .c [] .bit
  /-- Basis-state preparation `|0⟩`/`|1⟩` (dilated to a fresh environment input). -/
  | ket (b : Bool) : Term .c [] Q
  /-- Classical `if` on a first-order result. Arms are `(false, true)` = `(else, then)`. -/
  | cif : a.fo = true → Split Γ Γ₀ Δ → Term .c Γ₀ .bit → Term .c Δ a → Term .c Δ a →
      Term .c Γ a
  /-- Instantiation of a closed global definition (carried inline). -/
  | glob (name : String) (body : Term .c [] a) : Term .c [] a
  /-- **Measured iteration** `while(x. S) : X ⊸ X` (`docs/while-progress.tex` p. 2, rule (1)):
  the step `S` runs on the persistent first-order state `x : X` and returns `Bool ⊗ X`;
  `false` exits with the updated state, `true` feeds it to a fresh copy of `S`.  The body is
  closed except for the state (globals are inlined `glob` nodes), so a repeated body cannot
  capture an outer linear variable.

  `slot` is a compiler annotation, not source syntax: the frontend writes `0`, and the `while`
  back end (`Qif.While.Template`) renumbers the loops of a template so that distinct loop
  instances get distinct slots.  The finite (one-layer) passes treat `cwhile` as the opaque slot
  gate `Gate.call slot |X♯|` (`Qif.Dilate.slotQ`); its actual meaning, the least fixed point
  `Σ_r B ∘ D^r`, is the graded semantics of `QifProof/While`. -/
  | cwhile {X : Ty} (slot : Nat) (hfo : X.fo = true) (body : Term .c [X] (.tensor .bit X)) :
      Term .c [] (.arr X X)

namespace Term

/-! ### Smart constructors (canonical `++` splits) -/

/-- A Q-mode variable of a quantum type. -/
abbrev varQ (a : Ty) (h : a.quantum = true := by decide) : Term .q [a] a := .var a h
/-- A C-mode variable. -/
abbrev varC (a : Ty) : Term .c [a] a := .var a rfl

/-- Application with the function's context first. -/
abbrev app' {m : Mode} {Γ₁ Γ₂ : Ctx} {a b : Ty} (f : Term m Γ₁ (.arr a b)) (x : Term m Γ₂ a) :
    Term m (Γ₁ ++ Γ₂) b := .app (Split.cat Γ₁ Γ₂) f x
abbrev pair' {m : Mode} {Γ₁ Γ₂ : Ctx} {a b : Ty} (x : Term m Γ₁ a) (y : Term m Γ₂ b) :
    Term m (Γ₁ ++ Γ₂) (.tensor a b) := .pair (Split.cat Γ₁ Γ₂) x y
abbrev seq' {Γ₁ Γ₂ : Ctx} {a b : Ty} (x : Term .q Γ₁ a) (y : Term .q Γ₂ b) :
    Term .q (Γ₁ ++ Γ₂) (.seq a b) := .seq (Split.cat Γ₁ Γ₂) x y
abbrev mux' {Γ Δ : Ctx} {a : Ty} (c : Term .q Γ Q) (t e : Term .q Δ a) :
    Term .q (Γ ++ Δ) (.seq a Q) := .mux (Split.cat Γ Δ) c t e
abbrev letSeq' {Γ Δ Θ : Ctx} {a b c d : Ty} (M : Term .q Γ (.seq a b)) (N₁ : Term .q (a :: Δ) c)
    (N₂ : Term .q (b :: Θ) d) : Term .q (Γ ++ Δ ++ Θ) (.seq c d) :=
  .letSeq (List.append_assoc Γ Δ Θ ▸ Split.cat Γ (Δ ++ Θ)) (Split.cat Δ Θ) M N₁ N₂
abbrev embedQ {Γ : Ctx} {a : Ty} (t : Term .q Γ a) (hΓ : Γ.all Ty.quantum = true := by decide)
    (ha : a.quantum = true := by decide) : Term .c Γ a := .embed hΓ ha t
abbrev cast' (a b : Ty) (h : a.norm = b.norm := by decide) (ha : a.qfo = true := by decide)
    (hb : b.qfo = true := by decide) : Term .q [] (.arr a b) := .cast a b h ha hb
/-- `inj k K`, with the side condition by `decide`. -/
abbrev inj' (k K : Nat) (h : k ≤ K := by decide) :
    Term .q [] (.arr (.qreg k) (.qreg K)) := .inj k K h

/-- Number of derivation nodes. -/
def size {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Nat
  | var .. | unit | gate _ | inj .. | cast .. | meas | bconst _ | ket _ => 1
  | exch _ t | lam t | awaitQ _ t | expose _ t | assocL t | assocR t | interch t | embed _ _ t
  | glob _ t | cwhile _ _ t => t.size + 1
  | app _ t u | pair _ t u | letUnit _ t u | letPair _ t u | seq _ t u => t.size + u.size + 1
  | letSeq _ _ t u v | mux _ t u v | cif _ _ t u v => t.size + u.size + v.size + 1

/-- `true` iff no measured `while` occurs (finite programs: the Phase 1 compiler applies). -/
def whileFree {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Bool
  | var .. | unit | gate _ | inj .. | cast .. | meas | bconst _ | ket _ => true
  | exch _ t | lam t | awaitQ _ t | expose _ t | assocL t | assocR t | interch t | embed _ _ t
  | glob _ t => t.whileFree
  | app _ t u | pair _ t u | letUnit _ t u | letPair _ t u | seq _ t u =>
    t.whileFree && u.whileFree
  | letSeq _ _ t u v | mux _ t u v | cif _ _ t u v =>
    t.whileFree && u.whileFree && v.whileFree
  | cwhile .. => false

/-- Transport along an equality of contexts. -/
def castCtx {m : Mode} {Γ Γ' : Ctx} {a : Ty} (h : Γ = Γ') (t : Term m Γ a) : Term m Γ' a := h ▸ t

end Term

/-! ## Programs with reusable closed globals (C-mode) -/

/-- A closed global definition. -/
structure GDef where
  name : String
  ty : Ty
  body : Term .c [] ty

/-- An environment of closed global definitions, in definition order. -/
abbrev GEnv := List GDef

/-- Instantiate a global at a given type: `glob name body`.  Every use is a fresh
instantiation, so dilation issues fresh environment wires for it. -/
def GEnv.inst? (env : GEnv) (name : String) (a : Ty) : Option (Term .c [] a) :=
  match env.find? (·.name == name) with
  | some d => if h : d.ty = a then some (.glob name (h ▸ d.body)) else none
  | none => none

end Qif
