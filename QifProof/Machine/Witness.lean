import QifProof.Machine.Circ
import QifProof.Semantics.Pure
import Qif.Machine.Stack

/-!
# Witness tensors (`docs/operational-semantics.tex` §4)

Every machine datum denotes a tensor.  For `v : V_A(n, e)` the **witness**
`v.W i α o` is the amplitude with the `n` input wires in state `i`, the ports of `A` in the
assignment `α`, and the `e` side outputs in state `o` — the linear map `n, A⁻ → A⁺, e`.

* values: wires are identities, pairs are tensor products, a sequence value `⟨L | R⟩` contracts
  its middle list, a source closure contracts its environment with the closure's denotation,
  named gates and regroupings denote their source terms, an exposed closure returns the `F`
  ports on its side list, and the formal closure is the identity on its ports (η);
* plans: `pre`/`post` compose with the amplitude of the instruction list, `keep` and `case`
  are identities on the bypassed wires (`case` is block diagonal in the control);
* environments: tensor products.

A **client** `K : Client A B d f` denotes a kernel `K.ker i α β o` (extra inputs `i`, received
`A`-assignment `α`, produced `B`-assignment `β`, extra sides `o`).
-/

namespace Qif

open Basis Circ

/-! ## Assignment helpers -/

/-- First component of an assignment of `A ⊗ B` or `A ◁ B`. -/
abbrev Asn.fst {A B : Ty}
    (α : Basis (A.ports true ++ B.ports true) × Basis (A.ports false ++ B.ports false)) : Asn A :=
  ((split α.1).1, (split α.2).1)

/-- Second component of an assignment of `A ⊗ B` or `A ◁ B`. -/
abbrev Asn.snd {A B : Ty}
    (α : Basis (A.ports true ++ B.ports true) × Basis (A.ports false ++ B.ports false)) : Asn B :=
  ((split α.1).2, (split α.2).2)

/-- Pair two assignments. -/
abbrev Asn.mk2 {A B : Ty} (a : Asn A) (b : Asn B) :
    Basis (A.ports true ++ B.ports true) × Basis (A.ports false ++ B.ports false) :=
  (append a.1 b.1, append a.2 b.2)

/-- The assignment of `A ⊸ B` from an argument and a result assignment. -/
abbrev Asn.arrMk {A B : Ty} (α : Asn A) (β : Asn B) : Asn (.arr A B) :=
  (append α.2 β.1, append α.1 β.2)

/-- An assignment of `A ⊗ B` read as one of `A ◁ B` (the same ports). -/
abbrev Asn.ofTensor {A B : Ty} (γ : Asn (.tensor A B)) : Asn (.seq A B) := γ

/-- The argument part of an assignment of `A ⊸ B`. -/
abbrev Asn.arg {A B : Ty} (φ : Asn (.arr A B)) : Asn A := ((split φ.2).1, (split φ.1).1)

/-- The result part of an assignment of `A ⊸ B`. -/
abbrev Asn.res {A B : Ty} (φ : Asn (.arr A B)) : Asn B := ((split φ.1).2, (split φ.2).2)

section
variable {K : Type} [Scalar K] [GateInterp K]

/-! ## Witnesses -/

mutual

/-- The witness tensor of a value. -/
def Val.W : {A : Ty} → {n e : Nat} → Val A n e → List Bool → Asn A → List Bool → K
  | _, _, _, .unit, i, _, o => if i = [] ∧ o = [] then 1 else 0
  | _, _, _, .bitw, i, α, o => if bits α.1 = i ∧ o = [] then 1 else 0
  | _, _, _, .wire _, i, α, o => if bits α.1 = i ∧ o = [] then 1 else 0
  | _, _, _, .pair (n₁ := n₁) (e₁ := e₁) v₁ v₂ _ _, i, α, o =>
    v₁.W (i.take n₁) (Asn.fst α) (o.take e₁) * v₂.W (i.drop n₁) (Asn.snd α) (o.drop e₁)
  | _, _, _, .seqv (m := m) L R, i, α, o =>
    bitsum m (fun j => L.W i (Asn.fst α) j * R.W j (Asn.snd α) o)
  | _, _, _, .lam (Γ := Γ) t _ ρ, i, α, o => csum Γ (fun γ => ρ.W i γ o * sem (.lam t) γ α)
  | _, _, _, .prim g, i, α, o => if i = [] ∧ o = [] then sem (.gate g) () α else 0
  | _, _, _, .castv a b h ha hb, i, α, o =>
    if i = [] ∧ o = [] then sem (.cast a b h ha hb) () α else 0
  | _, _, _, .exposed (F := F) (e' := e') _ f _, i, α, o =>
    asum F (fun φ => if bits φ.1 = o.drop e' then
      f.W i (assoc (append α.1 φ.1), assoc (append α.2 φ.2)) (o.take e') else 0)
  | _, _, _, .formal _ _, i, α, o => if bits α.1 = i ∧ bits α.2 = o then 1 else 0

/-- The witness tensor of a plan. -/
def Plan.W : {A : Ty} → {n e : Nat} → Plan A n e → List Bool → Asn A → List Bool → K
  | _, _, _, .ret v, i, α, o => v.W i α o
  | _, n, _, .pre P T, i, α, o => bitsum n (fun j => T.W j α o * P.amp j i)
  | _, _, e, .post T P, i, α, o => bitsum e (fun j => P.amp o j * T.W i α j)
  | _, _, _, .keep (n := n) (e := e) _ T _ _, i, α, o =>
    if i.drop n = o.drop e then T.W (i.take n) α (o.take e) else 0
  | _, _, _, .case (n := n) (e := e) T₀ T₁ _ _, i, α, o =>
    if i.drop n = o.drop e then
      (if i.drop n = [true] then T₁.W (i.take n) α (o.take e) else T₀.W (i.take n) α (o.take e))
    else 0

/-- The witness tensor of an environment. -/
def Env.W : {Γ : Ctx} → {n e : Nat} → Env Γ n e → List Bool → CAsn Γ → List Bool → K
  | _, _, _, .nil, i, _, o => if i = [] ∧ o = [] then 1 else 0
  | _, _, _, .cons (n₁ := n₁) (e₁ := e₁) v ρ _ _, i, γ, o =>
    v.W (i.take n₁) γ.1 (o.take e₁) * ρ.W (i.drop n₁) γ.2 (o.drop e₁)

end

/-- The kernel of a client. -/
def Client.ker : {A B : Ty} → {d f : Nat} → Client A B d f →
    List Bool → Asn A → Asn B → List Bool → K
  | _, _, _, _, .appArg g, i, α, β, o => g.W i (Asn.arrMk α β) o
  | _, _, _, _, .appFun Tx, i, φ, β, o => if Asn.res φ = β then Tx.W i (Asn.arg φ) o else 0
  | _, _, _, _, .pairL U, i, α, γ, o => if Asn.fst γ = α then U.W i (Asn.snd γ) o else 0
  | _, _, _, _, .pairR v, i, β, γ, o => if Asn.snd γ = β then v.W i (Asn.fst γ) o else 0
  | _, _, _, _, .letUnit (Γ := Γ) N _ ρ, i, _, γ, o => csum Γ (fun δ => ρ.W i δ o * sem N δ γ)
  | _, _, _, _, .letPair (Γ := Γ) N _ ρ, i, α, γ, o =>
    csum Γ (fun δ => ρ.W i δ o * sem N (Asn.fst α, (Asn.snd α, δ)) γ)
  | _, _, _, _, .letSeq (d₁ := d₁) (f₁ := f₁) κ η, i, α, γ, o =>
    κ.ker (i.take d₁) (Asn.fst α) (Asn.fst γ) (o.take f₁) *
      η.ker (i.drop d₁) (Asn.snd α) (Asn.snd γ) (o.drop f₁)
  | _, _, _, _, .await (A := A) (B := B) _, _, α, γ, _ =>
    if α = Asn.ofTensor γ then 1 else 0
  | _, _, _, _, .expose (X := X) (A := A) (F := F) _, _, α, γ, _ =>
    if α = ((assoc γ.1, assoc γ.2) : Asn (.arr X (.seq A F))) then 1 else 0
  | _, _, _, _, .assocL (A := A) (B := B) (C := C), _, α, γ, _ =>
    if α = ((unassoc γ.1, unassoc γ.2) : Asn (.seq (.seq A B) C)) then 1 else 0
  | _, _, _, _, .assocR (A := A) (B := B) (C := C), _, α, γ, _ =>
    if α = ((assoc γ.1, assoc γ.2) : Asn (.seq A (.seq B C))) then 1 else 0
  | _, _, _, _, .interch (A := A) (B := B) (C := C) (D := D), _, α, γ, _ =>
    if α = ((Basis.mid γ.1, Basis.mid γ.2) : Asn (.tensor (.seq A C) (.seq B D))) then 1 else 0
  | _, _, _, _, .mux T₀ T₁, i, q, γ, o =>
    if q.1 = (split γ.1).2 then
      (if bits q.1 = [true] then T₁.W i (Asn.fst γ) o else T₀.W i (Asn.fst γ) o)
    else 0

end

/-! ## List arithmetic -/

theorem tk2 {l₁ l₂ : List Bool} {a c m : Nat} (h : l₁.length = a) (h' : a + c = m) :
    (l₁ ++ l₂).take m = l₁ ++ l₂.take c := by
  subst h; subst h'; exact List.take_length_add_append c

theorem dp2 {l₁ l₂ : List Bool} {a c m : Nat} (h : l₁.length = a) (h' : a + c = m) :
    (l₁ ++ l₂).drop m = l₂.drop c := by
  subst h; subst h'; exact List.drop_length_add_append c

theorem append_eq_iff {l₁ l₂ i : List Bool} {a : Nat} (h : l₁.length = a) :
    l₁ ++ l₂ = i ↔ l₁ = i.take a ∧ l₂ = i.drop a := by
  constructor
  · rintro rfl; exact ⟨(List.take_left' h).symm, (List.drop_left' h).symm⟩
  · rintro ⟨rfl, rfl⟩; exact List.take_append_drop _ _

theorem len_take {l : List Bool} {a n : Nat} (h : l.length = n) (ha : a ≤ n) :
    (l.take a).length = a := by simp; omega

theorem len_drop {l : List Bool} {a n m : Nat} (h : l.length = n) (ha : a + m = n) :
    (l.drop a).length = m := by simp; omega

theorem bits_nil_of {xs : Ports} (b : Basis xs) (h : xs.length = 0) : bits b = [] :=
  List.eq_nil_of_length_eq_zero (by rw [bits_length]; exact h)

theorem eq_nil_of_len {l : List Bool} (h : l.length = 0) : l = [] := List.eq_nil_of_length_eq_zero h

section
variable {K : Type} [Scalar K] [GateInterp K]

omit [GateInterp K] in
theorem ite_one_mul_ite_one (p q : Prop) [Decidable p] [Decidable q] :
    ((if p then 1 else 0) * (if q then 1 else 0) : K) = if p ∧ q then 1 else 0 := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]

omit [GateInterp K] in
/-- Products of two quote-shaped deltas. -/
theorem delta_prod {p₁ q₁ p₂ q₂ i o : List Bool} {a b : Nat} (hp : p₁.length = a)
    (hq : q₁.length = b) :
    ((if p₁ = i.take a ∧ q₁ = o.take b then 1 else 0) *
      (if p₂ = i.drop a ∧ q₂ = o.drop b then 1 else 0) : K) =
      if p₁ ++ p₂ = i ∧ q₁ ++ q₂ = o then 1 else 0 := by
  rw [ite_one_mul_ite_one]
  have e : ((p₁ = i.take a ∧ q₁ = o.take b) ∧ (p₂ = i.drop a ∧ q₂ = o.drop b)) ↔
      (p₁ ++ p₂ = i ∧ q₁ ++ q₂ = o) := by
    rw [append_eq_iff hp, append_eq_iff hq]
    constructor
    · rintro ⟨⟨h₁, h₃⟩, h₂, h₄⟩; exact ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩; exact ⟨⟨h₁, h₃⟩, h₂, h₄⟩
  simp only [e]

omit [GateInterp K] in
/-- A Kronecker delta over bit lists, in the shape produced by unfolding. -/
theorem bitsum_delta {n : Nat} (l : List Bool) (hl : l.length = n) (F G : List Bool → K)
    (h : ∀ x, x.length = n → G x = if x = l then F x else 0) : bitsum n G = F l := by
  rw [bitsum_congr h, bitsum_ite_eq l hl]

/-! ## Basic witness equations -/

@[simp] theorem Plan.W_cast {A : Ty} {n e n' e' : Nat} (h₁ : n = n') (h₂ : e = e') (T : Plan A n e)
    (i : List Bool) (α : Asn A) (o : List Bool) : ((T.cast h₁ h₂).W i α o : K) = T.W i α o := by
  subst h₁; subst h₂; rfl

theorem Plan.W_ret {A : Ty} {n e : Nat} (v : Val A n e) (i : List Bool) (α : Asn A)
    (o : List Bool) : ((Plan.ret v).W i α o : K) = v.W i α o := rfl

theorem Plan.W_pre {A : Ty} {n e : Nat} {P : Circ n} {f g : List Bool → List Bool}
    (hP : IsPerm (K := K) P f g) (T : Plan A n e) {i : List Bool} (hi : i.length = n) (α : Asn A)
    (o : List Bool) : ((Plan.pre P T).W i α o : K) = T.W (f i) α o :=
  hP.sum_out' hi _

theorem Plan.W_post {A : Ty} {n e : Nat} {P : Circ e} {f g : List Bool → List Bool}
    (hP : IsPerm (K := K) P f g) (T : Plan A n e) (i : List Bool) (α : Asn A) {o : List Bool}
    (ho : o.length = e) : ((Plan.post T P).W i α o : K) = T.W i α (g o) :=
  hP.sum_in ho _

theorem Plan.W_keep {A : Ty} {n e n' e' k : Nat} (T : Plan A n e) (hn : n + k = n')
    (he : e + k = e') {i₁ i₂ o₁ o₂ : List Bool} (h₁ : i₁.length = n) (h₂ : o₁.length = e)
    (α : Asn A) :
    ((Plan.keep k T hn he).W (i₁ ++ i₂) α (o₁ ++ o₂) : K) = if i₂ = o₂ then T.W i₁ α o₁ else 0 := by
  show (if (i₁ ++ i₂).drop n = (o₁ ++ o₂).drop e then T.W ((i₁ ++ i₂).take n) α ((o₁ ++ o₂).take e)
    else 0) = _
  rw [List.drop_left' h₁, List.drop_left' h₂, List.take_left' h₁, List.take_left' h₂]

theorem Plan.W_case {A : Ty} {n e n' e' : Nat} (T₀ T₁ : Plan A n e) (hn : n + 1 = n')
    (he : e + 1 = e') {i₁ i₂ o₁ o₂ : List Bool} (h₁ : i₁.length = n) (h₂ : o₁.length = e)
    (α : Asn A) :
    ((Plan.case T₀ T₁ hn he).W (i₁ ++ i₂) α (o₁ ++ o₂) : K) =
      if i₂ = o₂ then (if i₂ = [true] then T₁.W i₁ α o₁ else T₀.W i₁ α o₁) else 0 := by
  show (if (i₁ ++ i₂).drop n = (o₁ ++ o₂).drop e then
      (if (i₁ ++ i₂).drop n = [true] then T₁.W ((i₁ ++ i₂).take n) α ((o₁ ++ o₂).take e)
        else T₀.W ((i₁ ++ i₂).take n) α ((o₁ ++ o₂).take e)) else 0) = _
  rw [List.drop_left' h₁, List.drop_left' h₂, List.take_left' h₁, List.take_left' h₂]

/-- The keep plan read on a split side list. -/
theorem Plan.W_keep' {A : Ty} {n e n' e' k : Nat} (T : Plan A n e) (hn : n + k = n')
    (he : e + k = e') {i o₁ o₂ : List Bool} (hi : i.length = n') (h₂ : o₁.length = e) (α : Asn A) :
    ((Plan.keep k T hn he).W i α (o₁ ++ o₂) : K) =
      if i.drop n = o₂ then T.W (i.take n) α o₁ else 0 := by
  have := Plan.W_keep (K := K) T hn he (i₁ := i.take n) (i₂ := i.drop n) (o₁ := o₁) (o₂ := o₂)
    (len_take hi (by omega)) h₂ α
  rwa [List.take_append_drop] at this

/-! ## Sequence introduction and quoting -/

/-- The witness of `[keep(T) | keep(U)]` is the tensor product of the witnesses (7). -/
theorem seqIntro_W {A B : Ty} {n₁ e₁ n₂ e₂ : Nat} (T : Plan A n₁ e₁) (U : Plan B n₂ e₂)
    {i o : List Bool} (hi : i.length = n₁ + n₂) (ho : o.length = e₁ + e₂) (α : Asn (.seq A B)) :
    ((seqIntro T U).W i α o : K) =
      T.W (i.take n₁) (Asn.fst α) (o.take e₁) * U.W (i.drop n₁) (Asn.snd α) (o.drop e₁) := by
  simp only [seqIntro, Val.W]
  rw [bitsum_append]
  refine bitsum_delta (i.drop n₁) (len_drop hi rfl)
    (fun j₁ => T.W (i.take n₁) (Asn.fst α) (o.take e₁) * U.W j₁ (Asn.snd α) (o.drop e₁)) _
    (fun j₁ hj₁ => ?_)
  have hd : (o.drop e₁).length = e₂ := len_drop ho rfl
  have key : ∀ j₂, j₂.length = e₁ →
      ((Plan.post (.keep n₂ T rfl (Nat.add_comm _ _)) (.swap e₁ n₂ (Nat.add_comm _ _))).W i
          (Asn.fst α) (j₁ ++ j₂) *
        (Plan.post (.keep e₁ U rfl (Nat.add_comm _ _)) (.swap e₂ e₁ (Nat.add_comm _ _))).W
          (j₁ ++ j₂) (Asn.snd α) o : K) =
      if j₂ = o.take e₁ then
        (if j₁ = i.drop n₁ then T.W (i.take n₁) (Asn.fst α) j₂ * U.W j₁ (Asn.snd α) (o.drop e₁)
          else 0) else 0 := by
    intro j₂ hj₂
    rw [Plan.W_post (IsPerm.swap e₁ n₂ _ _) _ _ _ (by simp; omega),
      Plan.W_post (IsPerm.swap e₂ e₁ _ _) _ _ _ ho]
    simp only [List.drop_left' hj₁, List.take_left' hj₁]
    rw [Plan.W_keep' T rfl _ hi hj₂,
      Plan.W_keep U rfl _ hj₁ hd]
    by_cases h₂ : j₂ = o.take e₁
    · by_cases h₁ : j₁ = i.drop n₁
      · subst h₁ h₂; simp
      · simp [h₂, h₁, Ne.symm h₁]
    · simp [h₂]
  rw [bitsum_delta (o.take e₁) (len_take ho (by omega)) _ _ key]

/-- **The quote witness is the identity (η)**: `quote_A` passes `A⁺` from its inputs and
returns `A⁻` on its sides. -/
theorem Val.W_quote : (A : Ty) → {i o : List Bool} → i.length = A.pos → o.length = A.neg →
    (α : Asn A) → ((Val.quote A).W i α o : K) = if bits α.1 = i ∧ bits α.2 = o then 1 else 0
  | .one, i, o, hi, ho, α => by
    rw [eq_nil_of_len hi, eq_nil_of_len ho, bits_nil_of α.1 rfl, bits_nil_of α.2 rfl]; rfl
  | .bit, i, o, hi, ho, α => by
    rw [eq_nil_of_len ho, bits_nil_of α.2 rfl]
    show (if bits α.1 = i ∧ ([] : List Bool) = [] then 1 else 0) = _; rfl
  | .qreg k, i, o, hi, ho, α => by
    rw [eq_nil_of_len ho, bits_nil_of α.2 (by simp [Ty.ports])]
    show (if bits α.1 = i ∧ ([] : List Bool) = [] then 1 else 0) = _; rfl
  | .tensor A B, i, o, hi, ho, α => by
    show (Val.quote A).W (i.take A.pos) (Asn.fst α) (o.take A.neg) *
      (Val.quote B).W (i.drop A.pos) (Asn.snd α) (o.drop A.neg) = _
    have hi' : i.length = A.pos + B.pos := hi
    have ho' : o.length = A.neg + B.neg := ho
    rw [Val.W_quote A (len_take hi' (by omega)) (len_take ho' (by omega)),
      Val.W_quote B (len_drop hi' rfl) (len_drop ho' rfl), delta_prod (bits_pos_length _) (bits_neg_length _),
      ← bits_split, ← bits_split]; rfl
  | .seq A B, i, o, hi, ho, α => by
    have hi' : i.length = A.pos + B.pos := hi
    have ho' : o.length = A.neg + B.neg := ho
    show (seqIntro (.ret (Val.quote A)) (.ret (Val.quote B))).W i α o = _
    rw [seqIntro_W _ _ hi' ho', Plan.W_ret, Plan.W_ret,
      Val.W_quote A (len_take hi' (by omega)) (len_take ho' (by omega)),
      Val.W_quote B (len_drop hi' rfl) (len_drop ho' rfl), delta_prod (bits_pos_length _) (bits_neg_length _),
      ← bits_split, ← bits_split]; rfl
  | .arr _ _, _, _, _, _, _ => rfl

/-- The witness of the quoted environment. -/
theorem Env.W_quote : (Γ : Ctx) → {i o : List Bool} → i.length = ctxCnt true Γ →
    o.length = ctxCnt false Γ → (γ : CAsn Γ) →
    ((Env.quote Γ).W i γ o : K) =
      if bits (CAsn.inB Γ γ) = i ∧ bits (CAsn.outB Γ γ) = o then 1 else 0
  | [], i, o, hi, ho, γ => by
    rw [eq_nil_of_len hi, eq_nil_of_len ho]; rfl
  | A :: Γ, i, o, hi, ho, γ => by
    have hi' : i.length = A.pos + ctxCnt true Γ := hi
    have ho' : o.length = A.neg + ctxCnt false Γ := ho
    show (Val.quote A).W (i.take A.pos) γ.1 (o.take A.neg) *
      (Env.quote Γ).W (i.drop A.pos) γ.2 (o.drop A.neg) = _
    rw [Val.W_quote A (len_take hi' (by omega)) (len_take ho' (by omega)),
      Env.W_quote Γ (len_drop hi' rfl) (len_drop ho' rfl),
      delta_prod (bits_pos_length _) (bits_neg_length _)]
    simp only [CAsn.inB, CAsn.outB]
    erw [bits_append, bits_append]

/-! ## Environment splitting and exchange -/

/-- **Splitting an environment** (p. 12): the witness factors through the two parts, up to
the restoring permutations `πi`, `πo`. -/
theorem Env.split_spec : {Γ Γ₁ Γ₂ : Ctx} → {n e : Nat} → (s : Split Γ Γ₁ Γ₂) → (ρ : Env Γ n e) →
    ∃ fi gi fo go, IsPerm (K := K) (Env.split s ρ).πi fi gi ∧
      IsPerm (K := K) (Env.split s ρ).πo fo go ∧
      ∀ i o γ₁ γ₂, i.length = n → o.length = e →
        (ρ.W i (s.join γ₁ γ₂) o : K) =
          (Env.split s ρ).ρ₁.W ((fi i).take (Env.split s ρ).n₁) γ₁ ((go o).take (Env.split s ρ).e₁) *
          (Env.split s ρ).ρ₂.W ((fi i).drop (Env.split s ρ).n₁) γ₂ ((go o).drop (Env.split s ρ).e₁)
  | _, _, _, _, _, .nil, .nil => ⟨_, _, _, _, IsPerm.id 0, IsPerm.id 0, fun i o γ₁ γ₂ hi ho => by
      rw [eq_nil_of_len hi, eq_nil_of_len ho]; simp [Env.W, Env.split]⟩
  | _, _, _, _, _, .left s, .cons (n₁ := k) (e₁ := r) v ρ hn he => by
    obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.split_spec s ρ
    refine ⟨_, _, _, _, IsPerm.par hn (IsPerm.id k) hpi, IsPerm.par he (IsPerm.id r) hpo, ?_⟩
    intro i o γ₁ γ₂ hi ho
    have hk : (i.take k).length = k := len_take hi (by omega)
    have hr : (o.take r).length = r := len_take ho (by omega)
    show v.W (i.take k) γ₁.1 (o.take r) * ρ.W (i.drop k) (s.join γ₁.2 γ₂) (o.drop r) =
      (Env.cons v (Env.split s ρ).ρ₁ rfl rfl).W
        ((i.take k ++ fi (i.drop k)).take (k + (Env.split s ρ).n₁)) γ₁
        ((o.take r ++ go (o.drop r)).take (r + (Env.split s ρ).e₁)) *
      (Env.split s ρ).ρ₂.W ((i.take k ++ fi (i.drop k)).drop (k + (Env.split s ρ).n₁)) γ₂
        ((o.take r ++ go (o.drop r)).drop (r + (Env.split s ρ).e₁))
    rw [tk2 hk rfl, tk2 hr rfl, dp2 hk rfl, dp2 hr rfl]
    show _ = v.W ((i.take k ++ _).take k) γ₁.1 ((o.take r ++ _).take r) *
      (Env.split s ρ).ρ₁.W ((i.take k ++ _).drop k) γ₁.2 ((o.take r ++ _).drop r) * _
    rw [List.take_left' hk, List.take_left' hr, List.drop_left' hk, List.drop_left' hr,
      H _ _ _ _ (len_drop hi hn) (len_drop ho he), Lean.Grind.Semiring.mul_assoc]
  | _, _, _, _, _, .right s, .cons (n₁ := k) (e₁ := r) (n₂ := m) (e₂ := q) v ρ hn he => by
    obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.split_spec s ρ
    have hl := (Env.split s ρ).hn
    have hl' := (Env.split s ρ).he
    refine ⟨_, _, _, _, IsPerm.seq (IsPerm.par hn (IsPerm.id k) hpi)
        (IsPerm.par (by omega) (IsPerm.swap k (Env.split s ρ).n₁ _ rfl) (IsPerm.id _)),
      IsPerm.seq (IsPerm.par (by omega) (IsPerm.swap (Env.split s ρ).e₁ r _ rfl) (IsPerm.id _))
        (IsPerm.par he (IsPerm.id r) hpo), ?_⟩
    intro i o γ₁ γ₂ hi ho
    have hk : (i.take k).length = k := len_take hi (by omega)
    have hr : (o.take r).length = r := len_take ho (by omega)
    have hF : (fi (i.drop k)).length = m := hpi.len_f _ (len_drop hi hn)
    have hG : (go (o.drop r)).length = q := hpo.len_g _ (len_drop ho he)
    have hF1 : ((fi (i.drop k)).take (Env.split s ρ).n₁).length = (Env.split s ρ).n₁ :=
      len_take hF (by omega)
    have hG1 : ((go (o.drop r)).take (Env.split s ρ).e₁).length = (Env.split s ρ).e₁ :=
      len_take hG (by omega)
    rw [tk2 hk rfl, tk2 hr (Nat.add_comm r _), dp2 hk rfl, dp2 hr (Nat.add_comm r _),
      List.drop_left' hk, List.take_left' hk, List.drop_left' hr, List.take_left' hr]
    show (Env.cons v ρ hn he).W i (Split.join (.right s) γ₁ γ₂) o =
      (Env.split s ρ).ρ₁.W (List.take (Env.split s ρ).n₁ (_ ++ _ ++ _)) γ₁
        (List.take (Env.split s ρ).e₁ (_ ++ _ ++ _)) *
      (Env.cons v (Env.split s ρ).ρ₂ rfl rfl).W (List.drop (Env.split s ρ).n₁ (_ ++ _ ++ _)) γ₂
        (List.drop (Env.split s ρ).e₁ (_ ++ _ ++ _))
    rw [List.append_assoc, List.append_assoc, List.take_left' hF1, List.drop_left' hF1,
      List.take_left' hG1, List.drop_left' hG1]
    show v.W (i.take k) γ₂.1 (o.take r) * ρ.W (i.drop k) (s.join γ₁ γ₂.2) (o.drop r) =
      _ * (v.W ((i.take k ++ _).take k) γ₂.1 ((o.take r ++ _).take r) *
        (Env.split s ρ).ρ₂.W ((i.take k ++ _).drop k) γ₂.2 ((o.take r ++ _).drop r))
    rw [List.take_left' hk, List.take_left' hr, List.drop_left' hk, List.drop_left' hr,
      H _ _ _ _ (len_drop hi hn) (len_drop ho he)]
    grind

/-- **Exchanging an environment**: a relabelling up to the permutations `πi`, `πo`. -/
theorem Env.exch_spec : {Γ Δ : Ctx} → {n e : Nat} → (E : Exchange Γ Δ) → (ρ : Env Δ n e) →
    ∃ fi gi fo go, IsPerm (K := K) (Env.exch E ρ).πi fi gi ∧
      IsPerm (K := K) (Env.exch E ρ).πo fo go ∧
      ∀ i o γ, i.length = n → o.length = e →
        (ρ.W i γ o : K) = (Env.exch E ρ).ρ.W (fi i) (E.act γ) (go o)
  | _, _, _, _, .refl, ρ => ⟨_, _, _, _, IsPerm.id _, IsPerm.id _, fun _ _ _ _ _ => rfl⟩
  | _, _, _, _, .swap,
      .cons (n₁ := nb) (e₁ := eb) vb (.cons (n₁ := na) (e₁ := ea) (n₂ := n') (e₂ := e') va ρ hn₁ he₁)
        hn he => by
    refine ⟨_, _, _, _, IsPerm.par (by omega) (IsPerm.swap nb na _ rfl) (IsPerm.id n'),
      IsPerm.par (by omega) (IsPerm.swap ea eb _ rfl) (IsPerm.id e'), ?_⟩
    intro i o γ hi ho
    have h1 : (i.take nb).length = nb := len_take hi (by omega)
    have hd : (i.drop nb).length = na + n' := by simp; omega
    have h2 : ((i.drop nb).take na).length = na := len_take hd (by omega)
    have k1 : (o.take eb).length = eb := len_take ho (by omega)
    have kd : (o.drop eb).length = ea + e' := by simp; omega
    have k2 : ((o.drop eb).take ea).length = ea := len_take kd (by omega)
    show vb.W (i.take nb) γ.1 (o.take eb) *
        (va.W ((i.drop nb).take na) γ.2.1 ((o.drop eb).take ea) *
          ρ.W ((i.drop nb).drop na) γ.2.2 ((o.drop eb).drop ea)) =
      (Env.cons va (Env.cons vb ρ rfl rfl) (by omega) (by omega)).W
        ((i.take (nb + na)).drop nb ++ (i.take (nb + na)).take nb ++ i.drop (nb + na))
        (γ.2.1, (γ.1, γ.2.2))
        ((o.take (ea + eb)).drop eb ++ (o.take (ea + eb)).take eb ++ o.drop (ea + eb))
    rw [List.take_add, Nat.add_comm ea eb, List.take_add, List.drop_left' h1, List.take_left' h1,
      List.drop_left' k1, List.take_left' k1, ← List.drop_drop, ← List.drop_drop]
    show _ = va.W (List.take na (_ ++ _ ++ _)) γ.2.1 (List.take ea (_ ++ _ ++ _)) *
      (vb.W (List.take nb (List.drop na (_ ++ _ ++ _))) γ.1
          (List.take eb (List.drop ea (_ ++ _ ++ _))) *
        ρ.W (List.drop nb (List.drop na (_ ++ _ ++ _))) γ.2.2
          (List.drop eb (List.drop ea (_ ++ _ ++ _))))
    rw [List.append_assoc, List.append_assoc, List.take_left' h2, List.drop_left' h2,
      List.take_left' k2, List.drop_left' k2, List.take_left' h1, List.drop_left' h1,
      List.take_left' k1, List.drop_left' k1]
    grind
  | _, _, _, _, .keep E, .cons (n₁ := k) (e₁ := r) (n₂ := m) (e₂ := q) v ρ hn he => by
    obtain ⟨fi, gi, fo, go, hpi, hpo, H⟩ := Env.exch_spec E ρ
    refine ⟨_, _, _, _, IsPerm.par hn (IsPerm.id k) hpi, IsPerm.par he (IsPerm.id r) hpo, ?_⟩
    intro i o γ hi ho
    have hk : (i.take k).length = k := len_take hi (by omega)
    have hr : (o.take r).length = r := len_take ho (by omega)
    show v.W (i.take k) γ.1 (o.take r) * ρ.W (i.drop k) γ.2 (o.drop r) =
      v.W ((i.take k ++ fi (i.drop k)).take k) γ.1 ((o.take r ++ go (o.drop r)).take r) *
        (Env.exch E ρ).ρ.W ((i.take k ++ fi (i.drop k)).drop k) (E.act γ.2)
          ((o.take r ++ go (o.drop r)).drop r)
    rw [List.take_left' hk, List.take_left' hr, List.drop_left' hk, List.drop_left' hr,
      H _ _ _ (len_drop hi hn) (len_drop ho he)]
  | _, _, _, _, .comp E₁ E₂, ρ => by
    obtain ⟨fi₂, gi₂, fo₂, go₂, hpi₂, hpo₂, H₂⟩ := Env.exch_spec E₂ ρ
    obtain ⟨fi₁, gi₁, fo₁, go₁, hpi₁, hpo₁, H₁⟩ := Env.exch_spec E₁ (Env.exch E₂ ρ).ρ
    refine ⟨_, _, _, _, IsPerm.seq hpi₂ hpi₁, IsPerm.seq hpo₁ hpo₂, ?_⟩
    intro i o γ hi ho
    rw [H₂ i o γ hi ho, H₁ _ _ _ (hpi₂.len_f _ hi) (hpo₂.len_g _ ho)]
    rfl

end

end Qif
