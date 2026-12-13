import Qif.OpSem.QuantumClassical
import Qif.Channel
import Qif.Algebra.QOmega
import Qif.Sim

/-!
# Controlled-context term syntax and operational infrastructure (`Qif/OpSem/ControlledTerm.lean`)

First-order syntax, values, controlled evaluation contexts `CtrlCtx c`, linear wire/sink
typing, substitution, and sparse-state reduction for the coherent dilated `QifUnitary`
calculus over a fixed `N`-qubit register (`Fin N`) and `S` physical output sinks (`Fin S`).
-/

namespace Qif
namespace OpSem

/-- First-order terms of the coherent dilated calculus over `N` qubits and `S` sinks. -/
inductive CTerm (N S : Nat) : Type where
  | var (idx : Nat)
  | wire (q : Fin N)
  | unit
  | pair (M₁ M₂ : CTerm N S)
  | seq (M₁ M₂ : CTerm N S)
  | lam (A : Ty) (M : CTerm N S)
  | app (A : Ty) (M₁ M₂ : CTerm N S)
  | letUnit (M₁ M₂ : CTerm N S)
  | letPair (A B : Ty) (M₁ M₂ : CTerm N S)
  | letSeq (A B C₁ : Ty) (M K₁ K₂ : CTerm N S)
  | await (M : CTerm N S)
  | assocL (M : CTerm N S)
  | assocR (M : CTerm N S)
  | interch (M : CTerm N S)
  | qif (C M₁ M₀ : CTerm N S)
  | sink (ζ : Fin S) (M₁ M₂ : CTerm N S)
  | gate (k : Nat) (c : Circ k)

section Syntax
variable {N S : Nat}

/-- Build a nested wire-tuple matching `qTupleTy qs.length`. -/
def cWireTuple : List (Fin N) → CTerm N S
  | [] => .unit
  | [q] => .wire q
  | q :: q' :: qs => .pair (.wire q) (cWireTuple (q' :: qs))

/-- Extract the wire list from a `cWireTuple`. -/
def cWireTuple? : CTerm N S → Option (List (Fin N))
  | .unit => some []
  | .wire q => some [q]
  | .pair (.wire q) V =>
    match cWireTuple? V with
    | some (q' :: qs) => some (q :: q' :: qs)
    | _ => none
  | _ => none

theorem cWireTuple?_cWireTuple : (qs : List (Fin N)) → cWireTuple? (cWireTuple (S := S) qs) = some qs
  | [] => rfl
  | [_] => rfl
  | q :: q' :: qs => by
    simp only [cWireTuple, cWireTuple?]
    rw [cWireTuple?_cWireTuple (q' :: qs)]

theorem cWireTuple_of_cWireTuple? : {V : CTerm N S} → {qs : List (Fin N)} →
    cWireTuple? V = some qs → cWireTuple qs = V
  | .unit, _, h => by cases h; rfl
  | .wire q, _, h => by cases h; rfl
  | .pair (.wire q) V, _, h => by
    simp only [cWireTuple?] at h
    split at h
    · rename_i q' qs' heq
      cases h
      simp only [cWireTuple, cWireTuple_of_cWireTuple? heq]
    · cases h
  | .var _, _, h | .seq .., _, h | .lam .., _, h | .app .., _, h | .letUnit .., _, h
  | .letPair .., _, h | .letSeq .., _, h | .await _, _, h | .assocL _, _, h | .assocR _, _, h
  | .interch _, _, h | .qif .., _, h | .sink .., _, h | .gate .., _, h
  | .pair (.var _) _, _, h | .pair .unit _, _, h | .pair (.pair ..) _, _, h
  | .pair (.seq ..) _, _, h | .pair (.lam ..) _, _, h | .pair (.app ..) _, _, h
  | .pair (.letUnit ..) _, _, h | .pair (.letPair ..) _, _, h | .pair (.letSeq ..) _, _, h
  | .pair (.await _) _, _, h | .pair (.assocL _) _, _, h | .pair (.assocR _) _, _, h
  | .pair (.interch _) _, _, h | .pair (.qif ..) _, _, h | .pair (.sink ..) _, _, h
  | .pair (.gate ..) _, _, h => by
    simp [cWireTuple?] at h

/-- Syntactic value predicate (`wire`, `unit`, `⊗`, `◁`, `λ`, `gate`). -/
inductive IsCVal : CTerm N S → Prop where
  | wire (q : Fin N) : IsCVal (.wire q)
  | unit : IsCVal .unit
  | pair {V₁ V₂ : CTerm N S} : IsCVal V₁ → IsCVal V₂ → IsCVal (.pair V₁ V₂)
  | seq {V₁ V₂ : CTerm N S} : IsCVal V₁ → IsCVal V₂ → IsCVal (.seq V₁ V₂)
  | lam (A : Ty) (M : CTerm N S) : IsCVal (.lam A M)
  | gate (k : Nat) (c : Circ k) : IsCVal (.gate k c)

/-- Decidable check for syntactic values. -/
def isCValBool : CTerm N S → Bool
  | .wire _ | .unit | .lam .. | .gate .. => true
  | .pair M₁ M₂ | .seq M₁ M₂ => isCValBool M₁ && isCValBool M₂
  | _ => false

theorem isCValBool_eq_true_iff : ∀ {M : CTerm N S}, isCValBool M = true ↔ IsCVal M
  | .wire q => ⟨fun _ => .wire q, fun _ => rfl⟩
  | .unit => ⟨fun _ => .unit, fun _ => rfl⟩
  | .lam A M => ⟨fun _ => .lam A M, fun _ => rfl⟩
  | .gate k c => ⟨fun _ => .gate k c, fun _ => rfl⟩
  | .pair M₁ M₂ => by
    simp only [isCValBool, Bool.and_eq_true, isCValBool_eq_true_iff (M := M₁),
      isCValBool_eq_true_iff (M := M₂)]
    exact ⟨fun ⟨h₁, h₂⟩ => .pair h₁ h₂, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | .seq M₁ M₂ => by
    simp only [isCValBool, Bool.and_eq_true, isCValBool_eq_true_iff (M := M₁),
      isCValBool_eq_true_iff (M := M₂)]
    exact ⟨fun ⟨h₁, h₂⟩ => .seq h₁ h₂, fun h => by cases h; exact ⟨‹_›, ‹_›⟩⟩
  | .var _ | .app .. | .letUnit .. | .letPair .. | .letSeq .. | .await _ | .assocL _
  | .assocR _ | .interch _ | .qif .. | .sink .. =>
    ⟨fun h => by simp [isCValBool] at h, fun h => by cases h⟩

instance (M : CTerm N S) : Decidable (IsCVal M) :=
  decidable_of_iff (isCValBool M = true) isCValBool_eq_true_iff

theorem isCVal_cWireTuple : (qs : List (Fin N)) → IsCVal (cWireTuple (S := S) qs)
  | [] => .unit
  | [q] => .wire q
  | q :: q' :: qs => .pair (.wire q) (isCVal_cWireTuple (q' :: qs))

/-- Ground wire-tree values (`wire`, `unit`, `⊗`, `◁` only). -/
inductive IsGroundVal : CTerm N S → Prop where
  | wire (q : Fin N) : IsGroundVal (.wire q)
  | unit : IsGroundVal .unit
  | pair {V₁ V₂ : CTerm N S} : IsGroundVal V₁ → IsGroundVal V₂ → IsGroundVal (.pair V₁ V₂)
  | seq {V₁ V₂ : CTerm N S} : IsGroundVal V₁ → IsGroundVal V₂ → IsGroundVal (.seq V₁ V₂)

theorem IsGroundVal.toIsCVal : {V : CTerm N S} → IsGroundVal V → IsCVal V
  | _, .wire q => .wire q
  | _, .unit => .unit
  | _, .pair h₁ h₂ => .pair h₁.toIsCVal h₂.toIsCVal
  | _, .seq h₁ h₂ => .seq h₁.toIsCVal h₂.toIsCVal

/-- Collect the ordered wires of a ground value (`none` if non-ground). -/
def cGroundWires? : CTerm N S → Option (List (Fin N))
  | .wire q => some [q]
  | .unit => some []
  | .pair M₁ M₂ | .seq M₁ M₂ =>
    match cGroundWires? M₁, cGroundWires? M₂ with
    | some ws₁, some ws₂ => some (ws₁ ++ ws₂)
    | _, _ => none
  | _ => none

/-- Two ground values have the same constructor skeleton (`⊗`, `◁`, `()`, `wire`). -/
def sameGroundShape : CTerm N S → CTerm N S → Bool
  | .wire _, .wire _ => true
  | .unit, .unit => true
  | .pair M₁ M₂, .pair N₁ N₂ => sameGroundShape M₁ N₁ && sameGroundShape M₂ N₂
  | .seq M₁ M₂, .seq N₁ N₂ => sameGroundShape M₁ N₁ && sameGroundShape M₂ N₂
  | _, _ => false

theorem sameGroundShape_refl {V : CTerm N S} (h : IsGroundVal V) :
    sameGroundShape V V = true := by
  induction h with
  | wire _ | unit => rfl
  | pair _ _ ih₁ ih₂ => simp [sameGroundShape, ih₁, ih₂]
  | seq _ _ ih₁ ih₂ => simp [sameGroundShape, ih₁, ih₂]

theorem cGroundWires?_isSome {V : CTerm N S} (h : IsGroundVal V) :
    ∃ ws, cGroundWires? V = some ws := by
  induction h with
  | wire q => exact ⟨[q], rfl⟩
  | unit => exact ⟨[], rfl⟩
  | pair _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁
    obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨w₁ ++ w₂, by simp [cGroundWires?, h₁, h₂]⟩
  | seq _ _ ih₁ ih₂ =>
    obtain ⟨w₁, h₁⟩ := ih₁
    obtain ⟨w₂, h₂⟩ := ih₂
    exact ⟨w₁ ++ w₂, by simp [cGroundWires?, h₁, h₂]⟩

theorem isGroundVal_of_cGroundWires? : ∀ {V : CTerm N S} {ws : List (Fin N)},
    cGroundWires? V = some ws → IsGroundVal V
  | .wire q, _, h => by cases h; exact .wire q
  | .unit, _, h => by cases h; exact .unit
  | .pair M₁ M₂, _, h => by
    simp only [cGroundWires?] at h
    cases h₁ : cGroundWires? M₁ with
    | none => simp [h₁] at h
    | some w₁ =>
      cases h₂ : cGroundWires? M₂ with
      | none => simp [h₁, h₂] at h
      | some w₂ => exact .pair (isGroundVal_of_cGroundWires? h₁) (isGroundVal_of_cGroundWires? h₂)
  | .seq M₁ M₂, _, h => by
    simp only [cGroundWires?] at h
    cases h₁ : cGroundWires? M₁ with
    | none => simp [h₁] at h
    | some w₁ =>
      cases h₂ : cGroundWires? M₂ with
      | none => simp [h₁, h₂] at h
      | some w₂ => exact .seq (isGroundVal_of_cGroundWires? h₁) (isGroundVal_of_cGroundWires? h₂)
  | .var _, _, h | .lam .., _, h | .app .., _, h | .letUnit .., _, h | .letPair .., _, h
  | .letSeq .., _, h | .await _, _, h | .assocL _, _, h | .assocR _, _, h | .interch _, _, h
  | .qif .., _, h | .sink .., _, h | .gate .., _, h => by
    simp [cGroundWires?] at h

/-- Wrap leading sink assignments `(ζ₁ := q₁); …; (ζ_k := q_k); V`. -/
def wrapSinks : List (Fin S × Fin N) → CTerm N S → CTerm N S
  | [], M => M
  | (ζ, q) :: rest, M => .sink ζ (.wire q) (wrapSinks rest M)

/-- Strip leading sink assignments `(ζ := wire q)` into a prefix list and body. -/
def stripSinks : CTerm N S → List (Fin S × Fin N) × CTerm N S
  | .sink ζ (.wire q) rest =>
    let (pre, body) := stripSinks rest
    ((ζ, q) :: pre, body)
  | M => ([], M)

theorem wrapSinks_stripSinks : ∀ (M : CTerm N S),
    let (pre, body) := stripSinks M
    wrapSinks pre body = M
  | .sink ζ (.wire q) rest => by
    simp only [stripSinks, wrapSinks]
    exact congrArg (fun t => CTerm.sink ζ (.wire q) t) (wrapSinks_stripSinks rest)
  | .var _ | .wire _ | .unit | .pair .. | .seq .. | .lam .. | .app ..
  | .letUnit .. | .letPair .. | .letSeq .. | .await _ | .assocL _ | .assocR _
  | .interch _ | .qif .. | .gate .. | .sink _ (.var _) _ | .sink _ .unit _
  | .sink _ (.pair ..) _ | .sink _ (.seq ..) _ | .sink _ (.lam ..) _ | .sink _ (.app ..) _
  | .sink _ (.letUnit ..) _ | .sink _ (.letPair ..) _ | .sink _ (.letSeq ..) _
  | .sink _ (.await _) _ | .sink _ (.assocL _) _ | .sink _ (.assocR _) _
  | .sink _ (.interch _) _ | .sink _ (.qif ..) _ | .sink _ (.sink ..) _ | .sink _ (.gate ..) _ =>
    rfl

end Syntax

/-! ## Substitution -/

section Subst
variable {N S : Nat}

/-- Shift free de Bruijn variables `≥ cutoff` by `1`. -/
def CTerm.shift (cutoff : Nat) : CTerm N S → CTerm N S
  | .var idx => .var (if idx < cutoff then idx else idx + 1)
  | .wire q => .wire q
  | .unit => .unit
  | .pair M₁ M₂ => .pair (M₁.shift cutoff) (M₂.shift cutoff)
  | .seq M₁ M₂ => .seq (M₁.shift cutoff) (M₂.shift cutoff)
  | .lam A M => .lam A (M.shift (cutoff + 1))
  | .app A M₁ M₂ => .app A (M₁.shift cutoff) (M₂.shift cutoff)
  | .letUnit M₁ M₂ => .letUnit (M₁.shift cutoff) (M₂.shift cutoff)
  | .letPair A B M₁ M₂ => .letPair A B (M₁.shift cutoff) (M₂.shift (cutoff + 2))
  | .letSeq A B C₁ M N₁ N₂ =>
    .letSeq A B C₁ (M.shift cutoff) (N₁.shift (cutoff + 1)) (N₂.shift (cutoff + 1))
  | .await M => .await (M.shift cutoff)
  | .assocL M => .assocL (M.shift cutoff)
  | .assocR M => .assocR (M.shift cutoff)
  | .interch M => .interch (M.shift cutoff)
  | .qif C M₁ M₀ => .qif (C.shift cutoff) (M₁.shift cutoff) (M₀.shift cutoff)
  | .sink ζ M₁ M₂ => .sink ζ (M₁.shift cutoff) (M₂.shift cutoff)
  | .gate k c => .gate k c

/-- Substitute `V` for variable `k` and lower variables `> k` by `1`. -/
def CTerm.subst : CTerm N S → Nat → CTerm N S → CTerm N S
  | .var idx, k, V => if idx = k then V else if idx < k then .var idx else .var (idx - 1)
  | .wire q, _, _ => .wire q
  | .unit, _, _ => .unit
  | .pair M₁ M₂, k, V => .pair (M₁.subst k V) (M₂.subst k V)
  | .seq M₁ M₂, k, V => .seq (M₁.subst k V) (M₂.subst k V)
  | .lam A M, k, V => .lam A (M.subst (k + 1) (V.shift 0))
  | .app A M₁ M₂, k, V => .app A (M₁.subst k V) (M₂.subst k V)
  | .letUnit M₁ M₂, k, V => .letUnit (M₁.subst k V) (M₂.subst k V)
  | .letPair A B M₁ M₂, k, V =>
    .letPair A B (M₁.subst k V) (M₂.subst (k + 2) ((V.shift 0).shift 0))
  | .letSeq A B C₁ M N₁ N₂, k, V =>
    .letSeq A B C₁ (M.subst k V) (N₁.subst (k + 1) (V.shift 0)) (N₂.subst (k + 1) (V.shift 0))
  | .await M, k, V => .await (M.subst k V)
  | .assocL M, k, V => .assocL (M.subst k V)
  | .assocR M, k, V => .assocR (M.subst k V)
  | .interch M, k, V => .interch (M.subst k V)
  | .qif C M₁ M₀, k, V => .qif (C.subst k V) (M₁.subst k V) (M₀.subst k V)
  | .sink ζ M₁ M₂, k, V => .sink ζ (M₁.subst k V) (M₂.subst k V)
  | .gate k' c, _, _ => .gate k' c

/-- Substitute `V` for variable `0`. -/
abbrev CTerm.subst0 (M V : CTerm N S) : CTerm N S := M.subst 0 V

/-- Simultaneous substitution for `letPair`: `(V₁, V₂)` for variables `(0, 1)`. -/
abbrev CTerm.substPair (K V₁ V₂ : CTerm N S) : CTerm N S := (K.subst 0 V₁).subst 0 V₂

end Subst

/-! ## Controlled evaluation contexts (`Type 0`) -/

/-- Unary structural frame preserving the active branch control list `c`. -/
inductive UnaryFrame (N S : Nat) : Type where
  | appL (A : Ty) (M₂ : CTerm N S)
  | appR (A : Ty) (M₁ : CTerm N S)
  | pairL (M₂ : CTerm N S)
  | pairR (M₁ : CTerm N S)
  | seqL (M₂ : CTerm N S)
  | seqR (M₁ : CTerm N S)
  | letUnitL (M₂ : CTerm N S)
  | letUnitR (M₁ : CTerm N S)
  | letPairL (A B : Ty) (M₂ : CTerm N S)
  | letSeqL (A B C₁ : Ty) (K₁ K₂ : CTerm N S)
  | await
  | assocL
  | assocR
  | interch
  | qifCond (M₁ M₀ : CTerm N S)
  | sinkArg (ζ : Fin S) (M₂ : CTerm N S)
  | sinkBody (ζ : Fin S) (q : Fin N)

/-- Plug a term into a unary structural frame. -/
def UnaryFrame.plug {N S : Nat} : UnaryFrame N S → CTerm N S → CTerm N S
  | .appL A M₂, M => .app A M M₂
  | .appR A M₁, M => .app A M₁ M
  | .pairL M₂, M => .pair M M₂
  | .pairR M₁, M => .pair M₁ M
  | .seqL M₂, M => .seq M M₂
  | .seqR M₁, M => .seq M₁ M
  | .letUnitL M₂, M => .letUnit M M₂
  | .letUnitR M₁, M => .letUnit M₁ M
  | .letPairL A B M₂, M => .letPair A B M M₂
  | .letSeqL A B C₁ K₁ K₂, M => .letSeq A B C₁ M K₁ K₂
  | .await, M => .await M
  | .assocL, M => .assocL M
  | .assocR, M => .assocR M
  | .interch, M => .interch M
  | .qifCond M₁ M₀, M => .qif M M₁ M₀
  | .sinkArg ζ M₂, M => .sink ζ M M₂
  | .sinkBody ζ q, M => .sink ζ (.wire q) M

/-- Controlled evaluation contexts `E_c[·]` carrying the enclosing `(q, b)` branch controls.
Contexts do not enter under `λ`, and `qifThen`/`qifElse` push `(q, true)` / `(q, false)`
onto the active control list. -/
inductive CtrlCtx (N S : Nat) : List (Fin N × Bool) → Type where
  | hole : CtrlCtx N S []
  | ctx1 {c} (f : UnaryFrame N S) (E : CtrlCtx N S c) : CtrlCtx N S c
  | qifThen {c} (q : Fin N) (E : CtrlCtx N S c) (M₀ : CTerm N S) : CtrlCtx N S ((q, true) :: c)
  | qifElse {c} (q : Fin N) (M₁ : CTerm N S) (E : CtrlCtx N S c) : CtrlCtx N S ((q, false) :: c)

/-- Plug a term into a controlled evaluation context. -/
def CtrlCtx.plug {N S : Nat} : {c : List (Fin N × Bool)} → CtrlCtx N S c → CTerm N S → CTerm N S
  | _, .hole, M => M
  | _, .ctx1 f E, M => f.plug (E.plug M)
  | _, .qifThen q E M₀, M => .qif (.wire q) (E.plug M) M₀
  | _, .qifElse q M₁ E, M => .qif (.wire q) M₁ (E.plug M)

/-! ## Linear variable, register-wire, and sink typing -/

/-- Order-preserving linear splitting for arbitrary typed/wire lists. -/
inductive LinSplit {α : Type} : List α → List α → List α → Prop where
  | nil : LinSplit [] [] []
  | left {x Δ Δ₁ Δ₂} : LinSplit Δ Δ₁ Δ₂ → LinSplit (x :: Δ) (x :: Δ₁) Δ₂
  | right {x Δ Δ₁ Δ₂} : LinSplit Δ Δ₁ Δ₂ → LinSplit (x :: Δ) Δ₁ (x :: Δ₂)

/-- Linear typing judgment `Γ ; Δ ; Ω ⊢ M : A` for `CTerm N S`:
`Γ` holds bound λ/`let` variables, `Δ` holds distinct register qubit wires `Fin N`,
and `Ω` holds distinct physical output sinks `Fin S`. -/
inductive HasCType (N S : Nat) :
    List (Option Ty) → List (Fin N) → List (Fin S) → CTerm N S → Ty → Prop where
  | var {Γ k A} : singleVarCtx A Γ k → HasCType N S Γ [] [] (.var k) A
  | wire {Γ q} : AllNone Γ → HasCType N S Γ [q] [] (.wire q) Q
  | unit {Γ} : AllNone Γ → HasCType N S Γ [] [] .unit .one
  | pair {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ M₁ M₂ A B} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ A → HasCType N S Γ₂ Δ₂ Ω₂ M₂ B →
      HasCType N S Γ Δ Ω (.pair M₁ M₂) (.tensor A B)
  | seq {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ M₁ M₂ A B} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ A → HasCType N S Γ₂ Δ₂ Ω₂ M₂ B →
      HasCType N S Γ Δ Ω (.seq M₁ M₂) (.seq A B)
  | lam {Γ Δ Ω A B M} :
      HasCType N S (some A :: Γ) Δ Ω M B →
      HasCType N S Γ Δ Ω (.lam A M) (.arr A B)
  | app {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ M₁ M₂ A B} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ (.arr A B) → HasCType N S Γ₂ Δ₂ Ω₂ M₂ A →
      HasCType N S Γ Δ Ω (.app A M₁ M₂) B
  | letUnit {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ M₁ M₂ C} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ .one → HasCType N S Γ₂ Δ₂ Ω₂ M₂ C →
      HasCType N S Γ Δ Ω (.letUnit M₁ M₂) C
  | letPair {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ M₁ M₂ A B C} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ (.tensor A B) →
      HasCType N S (some A :: some B :: Γ₂) Δ₂ Ω₂ M₂ C →
      HasCType N S Γ Δ Ω (.letPair A B M₁ M₂) C
  | letSeq {Γ Γ₁ Γ₂ Γ₂₁ Γ₂₂ Δ Δ₁ Δ₂ Δ₂₁ Δ₂₂ Ω Ω₁ Ω₂ Ω₂₁ Ω₂₂ M K₁ K₂ A B C₁ C₂} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      SplitOpt Γ₂ Γ₂₁ Γ₂₂ → LinSplit Δ₂ Δ₂₁ Δ₂₂ → LinSplit Ω₂ Ω₂₁ Ω₂₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M (.seq A B) →
      HasCType N S (some A :: Γ₂₁) Δ₂₁ Ω₂₁ K₁ C₁ →
      HasCType N S (some B :: Γ₂₂) Δ₂₂ Ω₂₂ K₂ C₂ →
      HasCType N S Γ Δ Ω (.letSeq A B C₁ M K₁ K₂) (.seq C₁ C₂)
  | await {Γ Δ Ω M A B} :
      HasCType N S Γ Δ Ω M (.seq A B) → HasCType N S Γ Δ Ω (.await M) (.tensor A B)
  | assocL {Γ Δ Ω M A B C} :
      HasCType N S Γ Δ Ω M (.seq (.seq A B) C) →
      HasCType N S Γ Δ Ω (.assocL M) (.seq A (.seq B C))
  | assocR {Γ Δ Ω M A B C} :
      HasCType N S Γ Δ Ω M (.seq A (.seq B C)) →
      HasCType N S Γ Δ Ω (.assocR M) (.seq (.seq A B) C)
  | interch {Γ Δ Ω M A₁ A₂ B₁ B₂} :
      HasCType N S Γ Δ Ω M (.tensor (.seq A₁ B₁) (.seq A₂ B₂)) →
      HasCType N S Γ Δ Ω (.interch M) (.seq (.tensor A₁ A₂) (.tensor B₁ B₂))
  | qif {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ C M₁ M₀ A} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ C Q →
      HasCType N S Γ₂ Δ₂ Ω₂ M₁ A → HasCType N S Γ₂ Δ₂ Ω₂ M₀ A →
      HasCType N S Γ Δ Ω (.qif C M₁ M₀) (.seq A Q)
  | sink {Γ Γ₁ Γ₂ Δ Δ₁ Δ₂ Ω Ω₁ Ω₂ ζ M₁ M₂ A} :
      SplitOpt Γ Γ₁ Γ₂ → LinSplit Δ Δ₁ Δ₂ → LinSplit Ω Ω₁ Ω₂ →
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ Q → HasCType N S Γ₂ Δ₂ Ω₂ M₂ A →
      HasCType N S Γ Δ (ζ :: Ω) (.sink ζ M₁ M₂) A
  | gate {Γ k} (c : Circ k) :
      AllNone Γ → HasCType N S Γ [] [] (.gate k c) (.arr (qTupleTy k) (qTupleTy k))
  | perm {Γ Δ Δ' Ω Ω' M A} :
      List.Perm Δ Δ' → List.Perm Ω Ω' → HasCType N S Γ Δ Ω M A → HasCType N S Γ Δ' Ω' M A

/-! ## Higher-order Z/X dephaser SWITCH example (`Qif/Examples/Switch.lean`) -/

section SwitchCTerm

/-- Embed a primitive gate on `k = g.arity` qubits as a `CTerm` value. -/
def cGate {N S : Nat} (g : Gate) : CTerm N S :=
  .gate g.arity (.gate g rfl)

/-- Dilated Z-dephaser `λu. let d ◁ k = await (qif (meas_dil u α₀ ζ₀) then (ζ₁:=α₁; α₂) else (ζ₁:=α₂; X α₁)) in (ζ₂:=k; d)`. -/
def dzDil {N S : Nat} (α₀ α₁ α₂ : Fin N) (ζ₀ ζ₁ ζ₂ : Fin S) : CTerm N S :=
  .lam Q <|
    .letPair Q Q
      (.await
        (.qif
          (.letPair Q Q (.app (.tensor Q Q) (cGate .cx) (.pair (.var 0) (.wire α₀)))
            (.sink ζ₀ (.var 1) (.var 0)))
          (.sink ζ₁ (.wire α₁) (.wire α₂))
          (.sink ζ₁ (.wire α₂) (.app Q (cGate .x) (.wire α₁)))))
      (.sink ζ₂ (.var 1) (.var 0))

/-- Dilated X-dephaser `λu. H (Dz_dil (H u))`. -/
def dxDil {N S : Nat} (α₃ α₄ α₅ : Fin N) (ζ₃ ζ₄ ζ₅ : Fin S) : CTerm N S :=
  .lam Q <|
    .app Q (cGate .h) (.app Q (dzDil α₃ α₄ α₅ ζ₃ ζ₄ ζ₅) (.app Q (cGate .h) (.var 0)))

/-- Dilated higher-order quantum SWITCH over `N = 8` qubits (`c=0, x=1, α=2..7`)
and `S = 6` physical sinks (`ζ=0..5`):
`let f = Dz_dil in let g = Dx_dil in await (let h ◁ r = (qif c then λy. g (f y) else λy. f (g y)) in (h x ◁ r))`. -/
def switchCTerm : CTerm 8 6 :=
  .app (.arr Q Q)
    (.lam (.arr Q Q)
      (.app (.arr Q Q)
        (.lam (.arr Q Q)
          (.await
            (.letSeq (.arr Q Q) Q Q
              (.qif (.wire 0)
                (.lam Q (.app Q (.var 1) (.app Q (.var 2) (.var 0))))
                (.lam Q (.app Q (.var 2) (.app Q (.var 1) (.var 0)))))
              (.app Q (.var 0) (.wire 1))
              (.var 0))))
        (dxDil 5 6 7 3 4 5)))
    (dzDil 2 3 4 0 1 2)

end SwitchCTerm

/-! ## Sparse small-step reducer (decidable kernel-executable simulator) -/

section SimExec

/-- Extract bit `q` from a big-endian flat index on `N` qubits (`0` or `1`). -/
def flatBit (N : Nat) (q : Fin N) (idx : Nat) : Nat :=
  (idx / 2 ^ (N - 1 - q.val)) % 2

/-- Set bit `q` in a big-endian flat index on `N` qubits to `b ∈ {0, 1}`. -/
def setFlatBit (N : Nat) (q : Fin N) (b : Nat) (idx : Nat) : Nat :=
  let pow := 2 ^ (N - 1 - q.val)
  let cur := (idx / pow) % 2
  idx - cur * pow + b * pow

/-- Gather bits at `ws` into a big-endian flat index on `ws.length` qubits. -/
def gatherFlat (N : Nat) : (ws : List (Fin N)) → Nat → Nat
  | [], _ => 0
  | q :: ws, idx => flatBit N q idx * 2 ^ ws.length + gatherFlat N ws idx

/-- Scatter a big-endian flat index on `ws.length` qubits back into `ws` positions of `idx`. -/
def scatterFlat (N : Nat) : (ws : List (Fin N)) → Nat → Nat → Nat
  | [], _, idx => idx
  | q :: ws, val, idx =>
    let pow := 2 ^ ws.length
    let bit := (val / pow) % 2
    scatterFlat N ws (val % pow) (setFlatBit N q bit idx)

/-- Check whether all branch controls `(q, b) ∈ c` hold on flat index `idx`. -/
def ctrlMatchFlat (N : Nat) (c : List (Fin N × Bool)) (idx : Nat) : Bool :=
  c.all fun (q, b) => flatBit N q idx == if b then 1 else 0

/-- Permute wires `ws₁` into `ws₀` inside flat index `idx`. -/
def permFlat (N : Nat) (ws₀ ws₁ : List (Fin N)) (idx : Nat) : Nat :=
  scatterFlat N ws₀ (gatherFlat N ws₁ idx) idx

/-- Sparse action of a controlled gate `C_c cir_{ws}` on `SVec K`. -/
def applyCtrlGateSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    (N : Nat) (c : List (Fin N × Bool)) (ws : List (Fin N)) {k : Nat} (cir : Circ k)
    (v : Sim.SVec K) : Sim.SVec K :=
  let sub := Circ.toCircuit cir
  let active := v.filter fun e => ctrlMatchFlat N c e.1
  let inactive := v.filter fun e => !ctrlMatchFlat N c e.1
  let updated := active.flatMap fun e =>
    let inp := gatherFlat N ws e.1
    (Sim.apply sub [(inp, e.2)]).map fun out =>
      (scatterFlat N ws out.1 e.1, out.2)
  Sim.merge (inactive ++ updated)

/-- Sparse action of a controlled permutation `C_c ⌈σ⌉` mapping `ws₁ ↦ ws₀`. -/
def applyCtrlPermSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    (N : Nat) (c : List (Fin N × Bool)) (ws₀ ws₁ : List (Fin N))
    (v : Sim.SVec K) : Sim.SVec K :=
  Sim.merge <| v.map fun e =>
    if ctrlMatchFlat N c e.1 then (permFlat N ws₀ ws₁ e.1, e.2) else e

/-- Check whether a list of wire indices has no duplicates. -/
def nodupWires {N : Nat} : List (Fin N) → Bool
  | [] => true
  | q :: qs => !qs.contains q && nodupWires qs

/-- Check whether two wire lists are permutations of each other. -/
def isPermBool {N : Nat} : List (Fin N) → List (Fin N) → Bool
  | [], ys => ys.isEmpty
  | x :: xs, ys => ys.contains x && isPermBool xs (ys.erase x)

/-- Check whether all active branch control qubits are disjoint from `ws`. -/
def ctrlDisjointBool {N : Nat} (c : List (Fin N × Bool)) (ws : List (Fin N)) : Bool :=
  c.all fun qb => !ws.contains qb.1

/-- Check whether a list of sink assignments is strictly sorted by sink index `Fin S`. -/
def sinksSorted {N S : Nat} : List (Fin S × Fin N) → Bool
  | [] => true
  | [_] => true
  | (ζ₁, _) :: (ζ₂, q₂) :: rest => (ζ₁.val < ζ₂.val) && sinksSorted ((ζ₂, q₂) :: rest)

/-- Check whether two ground value forms `(ζ⃗₁ := a⃗₁); V₁` and `(ζ⃗₀ := a⃗₀); V₀`
match for `qif`-merge. -/
def readyQifMerge? {N S : Nat} (q : Fin N) (M₁ M₀ : CTerm N S) :
    Option (List (Fin S × Fin N) × List (Fin N) × List (Fin N) × CTerm N S) :=
  let (s₁, V₁) := stripSinks M₁
  let (s₀, V₀) := stripSinks M₀
  if sinksSorted s₁ && s₁.map Prod.fst == s₀.map Prod.fst && sameGroundShape V₁ V₀ then
    match cGroundWires? V₁, cGroundWires? V₀ with
    | some b₁, some b₀ =>
      let ws₁ := s₁.map Prod.snd ++ b₁
      let ws₀ := s₀.map Prod.snd ++ b₀
      if nodupWires ws₀ && isPermBool ws₀ ws₁ && !ws₀.contains q then
        some (s₀, ws₀, ws₁, V₀)
      else none
    | _, _ => none
  else none

/-- Detect a leading sink assignment `(ζ := wire q); body`. -/
def asSinkWire? {N S : Nat} : CTerm N S → Option (Fin S × Fin N × CTerm N S)
  | .sink ζ (.wire q) M => some (ζ, q, M)
  | _ => none

theorem asSinkWire?_eq_some {N S : Nat} : ∀ {M : CTerm N S} {ζ : Fin S} {q : Fin N} {R : CTerm N S},
    asSinkWire? M = some (ζ, q, R) → M = .sink ζ (.wire q) R
  | .sink _ (.wire _) _, _, _, _, h => by cases h; rfl
  | .var _, _, _, _, h | .wire _, _, _, _, h | .unit, _, _, _, h
  | .pair .., _, _, _, h | .seq .., _, _, _, h | .lam .., _, _, _, h | .app .., _, _, _, h
  | .letUnit .., _, _, _, h | .letPair .., _, _, _, h | .letSeq .., _, _, _, h
  | .await _, _, _, _, h | .assocL _, _, _, _, h | .assocR _, _, _, _, h
  | .interch _, _, _, _, h | .qif .., _, _, _, h | .gate .., _, _, _, h
  | .sink _ (.var _) _, _, _, _, h | .sink _ .unit _, _, _, _, h
  | .sink _ (.pair ..) _, _, _, _, h | .sink _ (.seq ..) _, _, _, _, h
  | .sink _ (.lam ..) _, _, _, _, h | .sink _ (.app ..) _, _, _, _, h
  | .sink _ (.letUnit ..) _, _, _, _, h | .sink _ (.letPair ..) _, _, _, _, h
  | .sink _ (.letSeq ..) _, _, _, _, h | .sink _ (.await _) _, _, _, _, h
  | .sink _ (.assocL _) _, _, _, _, h | .sink _ (.assocR _) _, _, _, _, h
  | .sink _ (.interch _) _, _, _, _, h | .sink _ (.qif ..) _, _, _, _, h
  | .sink _ (.sink ..) _, _, _, _, h | .sink _ (.gate ..) _, _, _, _, h => by
    simp [asSinkWire?] at h

/-- Executable deterministic single-step transition for controlled sparse simulation. -/
def stepCtrlTerm? {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N S : Nat} (c : List (Fin N × Bool)) (v : Sim.SVec K) :
    CTerm N S → Option (Sim.SVec K × CTerm N S)
  | .var _ | .wire _ | .unit | .lam .. | .gate .. => none
  | .pair M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.pair R M₂))
    | none =>
      match asSinkWire? M₂ with
      | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.pair M₁ R))
      | none =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .pair M₁' M₂)
        | none =>
          match stepCtrlTerm? c v M₂ with
          | some (v', M₂') => some (v', .pair M₁ M₂')
          | none => none
  | .seq M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.seq R M₂))
    | none =>
      match asSinkWire? M₂ with
      | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.seq M₁ R))
      | none =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .seq M₁' M₂)
        | none =>
          match stepCtrlTerm? c v M₂ with
          | some (v', M₂') => some (v', .seq M₁ M₂')
          | none => none
  | .app A M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.app A R M₂))
    | none =>
      match M₁ with
      | .lam _ body =>
        if isCValBool M₂ then some (v, body.subst0 M₂)
        else
          match asSinkWire? M₂ with
          | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.app A M₁ R))
          | none =>
            match stepCtrlTerm? c v M₂ with
            | some (v', M₂') => some (v', .app A M₁ M₂')
            | none => none
      | .gate k cir =>
        match cWireTuple? M₂ with
        | some ws =>
          if ws.length == k && nodupWires ws && ctrlDisjointBool c ws then
            some (applyCtrlGateSim N c ws cir v, M₂)
          else none
        | none =>
          match asSinkWire? M₂ with
          | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.app A M₁ R))
          | none =>
            match stepCtrlTerm? c v M₂ with
            | some (v', M₂') => some (v', .app A M₁ M₂')
            | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .app A M₁' M₂)
        | none =>
          match asSinkWire? M₂ with
          | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.app A M₁ R))
          | none =>
            match stepCtrlTerm? c v M₂ with
            | some (v', M₂') => some (v', .app A M₁ M₂')
            | none => none
  | .letUnit M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.letUnit R M₂))
    | none =>
      match M₁ with
      | .unit => some (v, M₂)
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .letUnit M₁' M₂)
        | none =>
          match asSinkWire? M₂ with
          | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.letUnit M₁ R))
          | none =>
            match stepCtrlTerm? c v M₂ with
            | some (v', M₂') => some (v', .letUnit M₁ M₂')
            | none => none
  | .letPair A B M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.letPair A B R M₂))
    | none =>
      match M₁ with
      | .pair V₁ V₂ =>
        if isCValBool V₁ && isCValBool V₂ then some (v, M₂.substPair V₁ V₂)
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .letPair A B M₁' M₂)
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .letPair A B M₁' M₂)
        | none => none
  | .letSeq A B C₁ M₁ N₁ N₂ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.letSeq A B C₁ R N₁ N₂))
    | none =>
      match M₁ with
      | .seq V₁ V₂ =>
        if isCValBool V₁ && isCValBool V₂ then some (v, .seq (N₁.subst0 V₁) (N₂.subst0 V₂))
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .letSeq A B C₁ M₁' N₁ N₂)
          | none => none
      | .qif (.wire q) B₁ B₀ =>
        match N₁ with
        | .var 0 =>
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .letSeq A B C₁ M₁' (.var 0) N₂)
          | none => none
        | _ =>
          some (v, .letSeq C₁ Q C₁ (.qif (.wire q) (N₁.subst0 B₁) (N₁.subst0 B₀)) (.var 0) N₂)
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .letSeq A B C₁ M₁' N₁ N₂)
        | none => none
  | .await M₁ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.await R))
    | none =>
      match M₁ with
      | .seq V₁ V₂ =>
        if isCValBool V₁ && isCValBool V₂ then some (v, .pair V₁ V₂)
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .await M₁')
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .await M₁')
        | none => none
  | .assocL M₁ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.assocL R))
    | none =>
      match M₁ with
      | .seq (.seq V₁ V₂) V₃ =>
        if isCValBool V₁ && isCValBool V₂ && isCValBool V₃ then some (v, .seq V₁ (.seq V₂ V₃))
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .assocL M₁')
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .assocL M₁')
        | none => none
  | .assocR M₁ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.assocR R))
    | none =>
      match M₁ with
      | .seq V₁ (.seq V₂ V₃) =>
        if isCValBool V₁ && isCValBool V₂ && isCValBool V₃ then some (v, .seq (.seq V₁ V₂) V₃)
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .assocR M₁')
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .assocR M₁')
        | none => none
  | .interch M₁ =>
    match asSinkWire? M₁ with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.interch R))
    | none =>
      match M₁ with
      | .pair (.seq V₁ V₂) (.seq V₃ V₄) =>
        if isCValBool V₁ && isCValBool V₂ && isCValBool V₃ && isCValBool V₄ then
          some (v, .seq (.pair V₁ V₃) (.pair V₂ V₄))
        else
          match stepCtrlTerm? c v M₁ with
          | some (v', M₁') => some (v', .interch M₁')
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .interch M₁')
        | none => none
  | .qif C M₁ M₀ =>
    match asSinkWire? C with
    | some (ζ, q, R) => some (v, .sink ζ (.wire q) (.qif R M₁ M₀))
    | none =>
      match C with
      | .wire q =>
        match stepCtrlTerm? ((q, true) :: c) v M₁ with
        | some (v', M₁') => some (v', .qif (.wire q) M₁' M₀)
        | none =>
          match stepCtrlTerm? ((q, false) :: c) v M₀ with
          | some (v', M₀') => some (v', .qif (.wire q) M₁ M₀')
          | none =>
            match readyQifMerge? q M₁ M₀ with
            | some (s₀, ws₀, ws₁, V₀) =>
              if ctrlDisjointBool c ws₀ then
                some (applyCtrlPermSim N ((q, true) :: c) ws₀ ws₁ v, wrapSinks s₀ (.seq V₀ (.wire q)))
              else none
            | none => none
      | _ =>
        match stepCtrlTerm? c v C with
        | some (v', C') => some (v', .qif C' M₁ M₀)
        | none => none
  | .sink ζ M₁ M₂ =>
    match asSinkWire? M₁ with
    | some (ζ₂, q₂, R) => some (v, .sink ζ₂ (.wire q₂) (.sink ζ R M₂))
    | none =>
      match M₁ with
      | .wire q₁ =>
        match asSinkWire? M₂ with
        | some (ζ₂, q₂, rest) =>
          if ζ₂.val < ζ.val then
            some (v, .sink ζ₂ (.wire q₂) (.sink ζ (.wire q₁) rest))
          else
            match stepCtrlTerm? c v M₂ with
            | some (v', M₂') => some (v', .sink ζ (.wire q₁) M₂')
            | none => none
        | none =>
          match stepCtrlTerm? c v M₂ with
          | some (v', M₂') => some (v', .sink ζ (.wire q₁) M₂')
          | none => none
      | _ =>
        match stepCtrlTerm? c v M₁ with
        | some (v', M₁') => some (v', .sink ζ M₁' M₂)
        | none => none

/-- Multi-step bounded execution of `stepCtrlTerm?`. -/
def runCtrlTerm {K : Type} [Scalar K] [CliffordT K] [DecidableEq K] {N S : Nat} :
    Nat → Sim.SVec K → CTerm N S → Sim.SVec K × CTerm N S
  | 0, v, M => (v, M)
  | n + 1, v, M =>
    match stepCtrlTerm? [] v M with
    | some (v', M') => runCtrlTerm n v' M'
    | none => (v, M)

/-- Extract a `Column` from a normal ground value form `(ζ⃗ := a⃗); V` over sparse vector `v`,
mapping `ζ` bits into the `S`-bit sink index and `V` wire bits into the output index. -/
def extractCtrlColumn {K : Type} (N S : Nat)
    (v : Sim.SVec K) (M : CTerm N S) : Option (Column K) :=
  let (sinks, body) := stripSinks M
  match cGroundWires? body with
  | none => none
  | some outWires =>
    let sinkWires := sinks.map Prod.snd
    some <| v.map fun (idx, amp) =>
      ((gatherFlat N sinkWires idx, gatherFlat N outWires idx), amp)

/-- Initial basis index for SWITCH input `i ∈ {0, 1, 2, 3}` (`c = i / 2`, `x = i % 2`, `α₀..α₅ = 1`):
`(((c * 2 + x) * 64) + 63)`. -/
def switchInitIndex (i : Nat) : Nat :=
  i * 64 + 63

/-- Extract all 4 columns of `switchCTerm` by running `stepCtrlTerm?` for `fuel` steps. -/
def switchOpSemColumns (fuel : Nat) : Option (List (Column QOmega)) :=
  let cols := (List.range 4).map fun i =>
    let (v, M) := runCtrlTerm fuel [(switchInitIndex i, (1 : QOmega))] switchCTerm
    extractCtrlColumn 8 6 v M
  if cols.all Option.isSome then
    some (cols.filterMap id)
  else none

end SimExec

end OpSem
end Qif
