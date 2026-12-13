import Qif.Machine.Circ

/-!
# Source-level quantum-classical small-step syntax (`Qif/OpSem/QuantumClassical.lean`)

Syntax, values, call-by-value left-to-right evaluation contexts, substitution,
and linear wire/variable typing for the closed C-mode quantum-classical language
with heap wire pointers `wire q`, projective measurement `meas`, basis-state
allocation `ket`, unitary application, and measured iteration `while(x. S)`.
-/

namespace Qif
namespace OpSem

/-- First-order qubit tuple type: `I` for `0`, `Q` for `1`, `Q ⊗ … ⊗ Q` for `k ≥ 2`. -/
def qTupleTy : Nat → Ty
  | 0 => .one
  | 1 => Q
  | k + 2 => .tensor Q (qTupleTy (k + 1))

theorem qTupleTy_fo : (k : Nat) → (qTupleTy k).fo = true
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by simp [qTupleTy, Ty.fo, Q, qTupleTy_fo (k + 1)]

/-- Loop cost label for source-level reductions: `whileUnfold` increments loop cost by `1`;
administrative, unitary, and measurement steps have cost `0`. -/
inductive QCLabel : Type where
  | det
  | loop
  | meas (b : Bool)
  deriving DecidableEq, Repr

/-- Runtime C-mode terms with de Bruijn variables `var` and heap wire pointers `wire`. -/
inductive RTerm : Type where
  | var (idx : Nat)
  | wire (q : Nat)
  | unit
  | bconst (b : Bool)
  | ket (b : Bool)
  | pair (M N : RTerm)
  | lam (A : Ty) (M : RTerm)
  | app (M N : RTerm)
  | letUnit (M N : RTerm)
  | letPair (M N : RTerm)
  | cif (C M₁ M₂ : RTerm)
  | meas (M : RTerm)
  | whileVal (X : Ty) (S : RTerm)
  | gateVal (k : Nat) (c : Circ k)

/-- Embed a primitive gate `g` as a unitary runtime value. -/
def gateTerm (g : Gate) : RTerm :=
  .gateVal g.arity (.gate g rfl)

/-- Construct a tuple of wire pointers matching `qTupleTy qs.length`. -/
def wireTuple : List Nat → RTerm
  | [] => .unit
  | [q] => .wire q
  | q :: q' :: qs => .pair (.wire q) (wireTuple (q' :: qs))

/-- Recover the wire list from a `wireTuple` value. -/
def wireList? : RTerm → Option (List Nat)
  | .unit => some []
  | .wire q => some [q]
  | .pair (.wire q) V =>
    match wireList? V with
    | some (q' :: qs) => some (q :: q' :: qs)
    | _ => none
  | _ => none

theorem wireList?_wireTuple : (qs : List Nat) → wireList? (wireTuple qs) = some qs
  | [] => rfl
  | [_] => rfl
  | q :: q' :: qs => by
    simp only [wireTuple, wireList?]
    rw [wireList?_wireTuple (q' :: qs)]

theorem wireTuple_of_wireList? : {V : RTerm} → {qs : List Nat} →
    wireList? V = some qs → wireTuple qs = V
  | .unit, _, h => by cases h; rfl
  | .wire q, _, h => by cases h; rfl
  | .pair (.wire q) V, _, h => by
    simp only [wireList?] at h
    split at h
    · rename_i q' qs' heq
      cases h
      simp only [wireTuple, wireTuple_of_wireList? heq]
    · cases h
  | .var _, _, h | .bconst _, _, h | .ket _, _, h | .lam .., _, h | .app .., _, h
  | .letUnit .., _, h | .letPair .., _, h | .cif .., _, h | .meas _, _, h
  | .whileVal .., _, h | .gateVal .., _, h | .pair (.var _) _, _, h | .pair .unit _, _, h
  | .pair (.bconst _) _, _, h | .pair (.ket _) _, _, h | .pair (.pair ..) _, _, h
  | .pair (.lam ..) _, _, h | .pair (.app ..) _, _, h | .pair (.letUnit ..) _, _, h
  | .pair (.letPair ..) _, _, h | .pair (.cif ..) _, _, h | .pair (.meas _) _, _, h
  | .pair (.whileVal ..) _, _, h | .pair (.gateVal ..) _, _, h => by
    simp [wireList?] at h

/-- Syntactic value predicate. -/
inductive IsVal : RTerm → Prop where
  | wire (q : Nat) : IsVal (.wire q)
  | unit : IsVal .unit
  | bconst (b : Bool) : IsVal (.bconst b)
  | pair {V₁ V₂ : RTerm} : IsVal V₁ → IsVal V₂ → IsVal (.pair V₁ V₂)
  | lam (A : Ty) (M : RTerm) : IsVal (.lam A M)
  | whileVal (X : Ty) (S : RTerm) : IsVal (.whileVal X S)
  | gateVal (k : Nat) (c : Circ k) : IsVal (.gateVal k c)

/-- Decidable check for syntactic values. -/
def isValBool : RTerm → Bool
  | .wire _ | .unit | .bconst _ | .lam .. | .whileVal .. | .gateVal .. => true
  | .pair M N => isValBool M && isValBool N
  | _ => false

theorem isValBool_eq_true_iff {M : RTerm} : isValBool M = true ↔ IsVal M := by
  induction M with
  | pair M N ih₁ ih₂ =>
    simp only [isValBool, Bool.and_eq_true, ih₁, ih₂]
    exact ⟨fun ⟨h₁, h₂⟩ => .pair h₁ h₂, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | wire q => exact ⟨fun _ => .wire q, fun _ => rfl⟩
  | unit => exact ⟨fun _ => .unit, fun _ => rfl⟩
  | bconst b => exact ⟨fun _ => .bconst b, fun _ => rfl⟩
  | lam A M => exact ⟨fun _ => .lam A M, fun _ => rfl⟩
  | whileVal X S => exact ⟨fun _ => .whileVal X S, fun _ => rfl⟩
  | gateVal k c => exact ⟨fun _ => .gateVal k c, fun _ => rfl⟩
  | var _ | ket _ | app _ _ | letUnit _ _ | letPair _ _ | cif _ _ _ | meas _ =>
    exact ⟨fun h => by simp [isValBool] at h, fun h => by cases h⟩

instance (M : RTerm) : Decidable (IsVal M) :=
  decidable_of_iff (isValBool M = true) isValBool_eq_true_iff

theorem isVal_wireTuple : (qs : List Nat) → IsVal (wireTuple qs)
  | [] => .unit
  | [q] => .wire q
  | q :: q' :: qs => .pair (.wire q) (isVal_wireTuple (q' :: qs))

/-! ## Call-by-value left-to-right evaluation contexts (`Type 0`) -/

/-- First-order call-by-value evaluation contexts. -/
inductive EvalCtx : Type where
  | hole
  | appL (E : EvalCtx) (N : RTerm)
  | appR (V : RTerm) (hV : IsVal V) (E : EvalCtx)
  | pairL (E : EvalCtx) (N : RTerm)
  | pairR (V : RTerm) (hV : IsVal V) (E : EvalCtx)
  | letUnit (E : EvalCtx) (N : RTerm)
  | letPair (E : EvalCtx) (N : RTerm)
  | cif (E : EvalCtx) (M₁ M₂ : RTerm)
  | meas (E : EvalCtx)

namespace EvalCtx

/-- Plug a term into an evaluation context. -/
def plug : EvalCtx → RTerm → RTerm
  | .hole, M => M
  | .appL E N, M => .app (E.plug M) N
  | .appR V _ E, M => .app V (E.plug M)
  | .pairL E N, M => .pair (E.plug M) N
  | .pairR V _ E, M => .pair V (E.plug M)
  | .letUnit E N, M => .letUnit (E.plug M) N
  | .letPair E N, M => .letPair (E.plug M) N
  | .cif E M₁ M₂, M => .cif (E.plug M) M₁ M₂
  | .meas E, M => .meas (E.plug M)

/-- Context composition `E₁[E₂[·]]`. -/
def comp : EvalCtx → EvalCtx → EvalCtx
  | .hole, E₂ => E₂
  | .appL E₁ N, E₂ => .appL (E₁.comp E₂) N
  | .appR V hV E₁, E₂ => .appR V hV (E₁.comp E₂)
  | .pairL E₁ N, E₂ => .pairL (E₁.comp E₂) N
  | .pairR V hV E₁, E₂ => .pairR V hV (E₁.comp E₂)
  | .letUnit E₁ N, E₂ => .letUnit (E₁.comp E₂) N
  | .letPair E₁ N, E₂ => .letPair (E₁.comp E₂) N
  | .cif E₁ M₁ M₂, E₂ => .cif (E₁.comp E₂) M₁ M₂
  | .meas E₁, E₂ => .meas (E₁.comp E₂)

theorem plug_comp (E₁ E₂ : EvalCtx) (M : RTerm) :
    (E₁.comp E₂).plug M = E₁.plug (E₂.plug M) := by
  induction E₁ <;> simp [comp, plug, *]

end EvalCtx

/-! ## Substitution (closed values substituted at de Bruijn indices) -/

/-- Shift free de Bruijn variables `≥ cutoff` by `1`. -/
def RTerm.shift (cutoff : Nat) : RTerm → RTerm
  | .var idx => .var (if idx < cutoff then idx else idx + 1)
  | .wire q => .wire q
  | .unit => .unit
  | .bconst b => .bconst b
  | .ket b => .ket b
  | .pair M N => .pair (M.shift cutoff) (N.shift cutoff)
  | .lam A M => .lam A (M.shift (cutoff + 1))
  | .app M N => .app (M.shift cutoff) (N.shift cutoff)
  | .letUnit M N => .letUnit (M.shift cutoff) (N.shift cutoff)
  | .letPair M N => .letPair (M.shift cutoff) (N.shift (cutoff + 2))
  | .cif C M₁ M₂ => .cif (C.shift cutoff) (M₁.shift cutoff) (M₂.shift cutoff)
  | .meas M => .meas (M.shift cutoff)
  | .whileVal X S => .whileVal X (S.shift (cutoff + 1))
  | .gateVal k c => .gateVal k c

/-- Substitute `V` for variable `k` and lower variables `> k` by `1`. -/
def RTerm.subst : RTerm → Nat → RTerm → RTerm
  | .var idx, k, V => if idx = k then V else if idx < k then .var idx else .var (idx - 1)
  | .wire q, _, _ => .wire q
  | .unit, _, _ => .unit
  | .bconst b, _, _ => .bconst b
  | .ket b, _, _ => .ket b
  | .pair M₁ M₂, k, V => .pair (M₁.subst k V) (M₂.subst k V)
  | .lam A M₁, k, V => .lam A (M₁.subst (k + 1) (V.shift 0))
  | .app M₁ M₂, k, V => .app (M₁.subst k V) (M₂.subst k V)
  | .letUnit M₁ M₂, k, V => .letUnit (M₁.subst k V) (M₂.subst k V)
  | .letPair M₁ M₂, k, V => .letPair (M₁.subst k V) (M₂.subst (k + 2) ((V.shift 0).shift 0))
  | .cif C M₁ M₂, k, V => .cif (C.subst k V) (M₁.subst k V) (M₂.subst k V)
  | .meas M₁, k, V => .meas (M₁.subst k V)
  | .whileVal X S, k, V => .whileVal X (S.subst (k + 1) (V.shift 0))
  | .gateVal k' c, _, _ => .gateVal k' c

/-- Substitute a value for variable `0`. -/
abbrev RTerm.subst0 (M V : RTerm) : RTerm := M.subst 0 V

/-- Simultaneous substitution for `letPair`: `(V₁, V₂)` for variables `(0, 1)`. -/
abbrev RTerm.substPair (N V₁ V₂ : RTerm) : RTerm := (N.subst 0 V₁).subst 0 V₂

/-! ## Linear variable and wire typing -/

/-- Linear context splitting over `List (Option Ty)`: `none` marks a consumed slot so
de Bruijn indices remain invariant. -/
inductive SplitOpt : List (Option Ty) → List (Option Ty) → List (Option Ty) → Prop where
  | nil : SplitOpt [] [] []
  | none {Γ Γ₁ Γ₂} : SplitOpt Γ Γ₁ Γ₂ → SplitOpt (none :: Γ) (none :: Γ₁) (none :: Γ₂)
  | left {Γ Γ₁ Γ₂ A} : SplitOpt Γ Γ₁ Γ₂ → SplitOpt (some A :: Γ) (some A :: Γ₁) (none :: Γ₂)
  | right {Γ Γ₁ Γ₂ A} : SplitOpt Γ Γ₁ Γ₂ → SplitOpt (some A :: Γ) (none :: Γ₁) (some A :: Γ₂)

/-- Predicate that a variable context has no live linear variables. -/
def AllNone : List (Option Ty) → Prop
  | [] => True
  | none :: Γ => AllNone Γ
  | some _ :: _ => False

/-- Context with a single live variable `A` at position `k`. -/
def singleVarCtx (A : Ty) : List (Option Ty) → Nat → Prop
  | none :: Γ, k + 1 => singleVarCtx A Γ k
  | some B :: Γ, 0 => B = A ∧ AllNone Γ
  | _, _ => False

/-- Linear splitting of distinct heap wire lists (`Δ` is an interleaving of `Δ₁` and `Δ₂`). -/
inductive WireSplit : List Nat → List Nat → List Nat → Prop where
  | nil : WireSplit [] [] []
  | left {q Δ Δ₁ Δ₂} : WireSplit Δ Δ₁ Δ₂ → WireSplit (q :: Δ) (q :: Δ₁) Δ₂
  | right {q Δ Δ₁ Δ₂} : WireSplit Δ Δ₁ Δ₂ → WireSplit (q :: Δ) Δ₁ (q :: Δ₂)

/-- Wire permutation / reordering equivalence (`Perm`). -/
def WirePerm (Δ₁ Δ₂ : List Nat) : Prop := List.Perm Δ₁ Δ₂

/-- Linear quantum-classical typing judgment `n | Γ ; Δ ⊢ M : A`. -/
inductive HasType (n : Nat) : List (Option Ty) → List Nat → RTerm → Ty → Prop where
  | var {Γ k A} : singleVarCtx A Γ k → HasType n Γ [] (.var k) A
  | wire {Γ q} : AllNone Γ → q < n → HasType n Γ [q] (.wire q) Q
  | unit {Γ} : AllNone Γ → HasType n Γ [] .unit .one
  | bconst {Γ b} : AllNone Γ → HasType n Γ [] (.bconst b) .bit
  | ket {Γ b} : AllNone Γ → HasType n Γ [] (.ket b) Q
  | pair {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ M N A B} :
      SplitOpt Γ Γ₁ Γ₂ → WireSplit Δ Δ₁ Δ₂ →
      HasType n Γ₁ Δ₁ M A → HasType n Γ₂ Δ₂ N B →
      HasType n Γ Δ (.pair M N) (.tensor A B)
  | lam {Γ Δ A B M} :
      HasType n (some A :: Γ) Δ M B →
      HasType n Γ Δ (.lam A M) (.arr A B)
  | app {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ M N A B} :
      SplitOpt Γ Γ₁ Γ₂ → WireSplit Δ Δ₁ Δ₂ →
      HasType n Γ₁ Δ₁ M (.arr A B) → HasType n Γ₂ Δ₂ N A →
      HasType n Γ Δ (.app M N) B
  | letUnit {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ M N C} :
      SplitOpt Γ Γ₁ Γ₂ → WireSplit Δ Δ₁ Δ₂ →
      HasType n Γ₁ Δ₁ M .one → HasType n Γ₂ Δ₂ N C →
      HasType n Γ Δ (.letUnit M N) C
  | letPair {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ M N A B C} :
      SplitOpt Γ Γ₁ Γ₂ → WireSplit Δ Δ₁ Δ₂ →
      HasType n Γ₁ Δ₁ M (.tensor A B) → HasType n (some A :: some B :: Γ₂) Δ₂ N C →
      HasType n Γ Δ (.letPair M N) C
  | cif {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ C M₁ M₂ A} :
      SplitOpt Γ Γ₁ Γ₂ → WireSplit Δ Δ₁ Δ₂ →
      HasType n Γ₁ Δ₁ C .bit → HasType n Γ₂ Δ₂ M₁ A → HasType n Γ₂ Δ₂ M₂ A →
      HasType n Γ Δ (.cif C M₁ M₂) A
  | meas {Γ Δ M} :
      HasType n Γ Δ M Q → HasType n Γ Δ (.meas M) .bit
  | whileVal {Γ X S} :
      AllNone Γ → X.fo = true →
      HasType n [some X] [] S (.tensor .bit X) →
      HasType n Γ [] (.whileVal X S) (.arr X X)
  | gateVal {Γ k} (c : Circ k) :
      AllNone Γ → HasType n Γ [] (.gateVal k c) (.arr (qTupleTy k) (qTupleTy k))
  | wirePerm {Γ Δ Δ' M A} :
      List.Perm Δ Δ' → HasType n Γ Δ M A → HasType n Γ Δ' M A

/-- Valid linear wire invariant on heap of size `n`. -/
def ValidWires (n : Nat) (Δ : List Nat) : Prop :=
  Δ.Nodup ∧ ∀ q ∈ Δ, q < n

end OpSem
end Qif
