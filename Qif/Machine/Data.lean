import Qif.Machine.Circ
import Qif.Machine.Prep

/-!
# Machine data (`docs/operational-semantics.tex` §4.1, `docs/manual.md` §4)

`Val A n e` is a value of type `A` with `n` physical input wires and `e` ordered **side outputs**
(wires the value owes to its context); `Plan A n e` is a finite computation plan.  Every value
and plan satisfies the width equation (1) `n = w(A) + e` (`Val.inv`, `Plan.inv`), so a value of
negative width is perfectly possible.  All data are intrinsically typed: there is no ill-typed
machine state.

Values: unit, a bit, a qubit register, pairs, **sequence values** `⟨L | R⟩` (3), and code:
source closures (`lam`), named primitive gates (`prim`), register regroupings (`castv`),
**exposed closures** `h_f` (9) and **formal quote closures** (`formal`, p. 9).

Plans: `ret`, `pre(P, T)`, `post(T, P)`, `keep_k(T)` (the last `k` inputs pass to the last `k`
side outputs) and `case(T₀, T₁)` (the last input is the control and is passed to the last side
output).  Instruction lists `P` are forward `Circ`s: nothing here can invert a circuit.

Nat indices involving arithmetic carry explicit equality fields, so that data can
be built at any index expression and every constructor can be matched on.
-/

namespace Qif

mutual

/-- Machine values `V_A(n, e)`. -/
inductive Val : Ty → Nat → Nat → Type where
  | unit : Val .one 0 0
  | bitw : Val .bit 1 0
  | wire (k : Nat) : Val (.qreg k) k 0
  | pair {A B : Ty} {n₁ e₁ n₂ e₂ n e : Nat} (v₁ : Val A n₁ e₁) (v₂ : Val B n₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) : Val (.tensor A B) n e
  /-- A sequence value `⟨L | R⟩`: all wires required by the second stage arrive from the
  first stage, on the `m` middle positions. -/
  | seqv {A B : Ty} {n m e : Nat} (L : Plan A n m) (R : Plan B m e) : Val (.seq A B) n e
  /-- A source closure: an injection-free body (argument at position 0) and its environment. -/
  | lam {A B : Ty} {Γ : Ctx} {n e : Nat} (t : Term .q (A :: Γ) B) (h : t.injFree = true)
      (ρ : Env Γ n e) : Val (.arr A B) n e
  /-- A named primitive gate (no captures). -/
  | prim (g : Gate) : Val (.arr g.ty g.ty) 0 0
  /-- A regrouping of qubit registers between first-order types. -/
  | castv (a b : Ty) (h : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true) :
      Val (.arr a b) 0 0
  /-- The exposed closure `h_f` of `f : X ⊸ (A ◁ F)` (9): it owns all input positions of `f`
  and returns the `F` wires (`b = F⁺` of them) on its side list. -/
  | exposed {X A F : Ty} {n e' e : Nat} (hF : F.fo = true) (f : Val (.arr X (.seq A F)) n e')
      (he : e' + F.pos = e) : Val (.arr X A) n e
  /-- The formal input closure `quote_{A ⊸ B}` on `A⁻ B⁺`, with sides `A⁺ B⁻` (p. 9). -/
  | formal (A B : Ty) : Val (.arr A B) (A.neg + B.pos) (A.pos + B.neg)

/-- Finite computation plans `T_A(n, e)` (p. 4). -/
inductive Plan : Ty → Nat → Nat → Type where
  | ret {A : Ty} {n e : Nat} (v : Val A n e) : Plan A n e
  | pre {A : Ty} {n e : Nat} (P : Circ n) (T : Plan A n e) : Plan A n e
  | post {A : Ty} {n e : Nat} (T : Plan A n e) (P : Circ e) : Plan A n e
  | keep {A : Ty} {n e n' e' : Nat} (k : Nat) (T : Plan A n e) (hn : n + k = n')
      (he : e + k = e') : Plan A n' e'
  | case {A : Ty} {n e n' e' : Nat} (T₀ T₁ : Plan A n e) (hn : n + 1 = n') (he : e + 1 = e') :
      Plan A n' e'

/-- Environments: values for the context variables; inputs and side lists concatenate in
context order. -/
inductive Env : Ctx → Nat → Nat → Type where
  | nil : Env [] 0 0
  | cons {A : Ty} {Γ : Ctx} {n₁ e₁ n₂ e₂ n e : Nat} (v : Val A n₁ e₁) (ρ : Env Γ n₂ e₂)
      (hn : n₁ + n₂ = n) (he : e₁ + e₂ = e) : Env (A :: Γ) n e

end

/-! ## The width invariant (1) -/

mutual

/-- **Width equation (1)** for values: `n = w(A) + e`, i.e. `n + A⁻ = A⁺ + e`. -/
theorem Val.inv : {A : Ty} → {n e : Nat} → Val A n e → n + A.neg = A.pos + e
  | _, _, _, .unit => rfl
  | _, _, _, .bitw => rfl
  | _, _, _, .wire _ => by cnt_simp
  | _, _, _, .pair v₁ v₂ hn he => by
    have h₁ := v₁.inv; have h₂ := v₂.inv; cnt_simp; omega
  | _, _, _, .seqv L R => by have h₁ := L.inv; have h₂ := R.inv; cnt_simp; omega
  | _, _, _, .lam t h ρ => by have h₁ := ρ.inv; have h₂ := t.balanced h; cnt_simp; omega
  | _, _, _, .prim g => by cnt_simp <;> omega
  | _, _, _, .castv _ _ h _ _ => by
    have h₁ := Ty.cnt_of_norm h true; have h₂ := Ty.cnt_of_norm h false; cnt_simp; omega
  | _, _, _, .exposed hF f he => by
    have h₁ := f.inv; have h₂ := Ty.neg_of_fo _ hF; cnt_simp; omega
  | _, _, _, .formal _ _ => by cnt_simp <;> omega

/-- Width equation (1) for plans. -/
theorem Plan.inv : {A : Ty} → {n e : Nat} → Plan A n e → n + A.neg = A.pos + e
  | _, _, _, .ret v => v.inv
  | _, _, _, .pre _ T => T.inv
  | _, _, _, .post T _ => T.inv
  | _, _, _, .keep _ T hn he => by have := T.inv; omega
  | _, _, _, .case T _ hn he => by have := T.inv; omega

/-- Width equation for environments: `n + Γ⁻ = Γ⁺ + e`. -/
theorem Env.inv : {Γ : Ctx} → {n e : Nat} → Env Γ n e → n + ctxCnt false Γ = ctxCnt true Γ + e
  | _, _, _, .nil => rfl
  | _, _, _, .cons v ρ hn he => by have h₁ := v.inv; have h₂ := ρ.inv; cnt_simp; omega

end

/-- A plan for `A ◁ B` has a nonnegative middle width `m = n - w(A)` (witnessed by the actual
middle list at every return leaf). -/
theorem Plan.seqOk : {S : Ty} → {n e : Nat} → (T : Plan S n e) →
    ∀ {A B : Ty}, S = .seq A B → A.pos ≤ n + A.neg
  | _, _, _, .ret v, _, _, hS => by
    subst hS
    cases v with
    | seqv L R => have := L.inv; omega
  | _, _, _, .pre _ T, _, _, hS => T.seqOk hS
  | _, _, _, .post T _, _, _, hS => T.seqOk hS
  | _, _, _, .keep _ T hn _, _, _, hS => by have := T.seqOk hS; omega
  | _, _, _, .case T _ hn _, _, _, hS => by have := T.seqOk hS; omega

/-- The middle width of a split: `m = n - w(A)`. -/
def mid (A : Ty) (n : Nat) : Nat := n + A.neg - A.pos

theorem mid_eq {A B : Ty} {n m e : Nat} (L : Plan A n m) (_ : Plan B m e) : m = mid A n := by
  have := L.inv; simp only [mid]; omega

/-! ## Casts -/

/-- Transport a plan along equalities of its widths. -/
def Plan.cast {A : Ty} {n e n' e' : Nat} (h₁ : n = n') (h₂ : e = e') (T : Plan A n e) :
    Plan A n' e' := h₁ ▸ h₂ ▸ T

@[simp] theorem Plan.cast_rfl {A : Ty} {n e : Nat} (T : Plan A n e) : T.cast rfl rfl = T := rfl

/-! ## Quoting (p. 9) -/

/-- Sequence introduction (7): `[keep_d(T) | keep_e(U)]` for `T : T_A(n, e)`, `U : T_B(d, f)`.
The middle list holds `U`'s inputs, then `T`'s sides; the final sides are `e, f`. -/
def seqIntro {A B : Ty} {n₁ e₁ n₂ e₂ : Nat} (T : Plan A n₁ e₁) (U : Plan B n₂ e₂) :
    Val (.seq A B) (n₁ + n₂) (e₁ + e₂) :=
  .seqv (.post (.keep n₂ T rfl (Nat.add_comm _ _)) (.swap e₁ n₂ (Nat.add_comm _ _)))
    (.post (.keep e₁ U rfl (Nat.add_comm _ _)) (.swap e₂ e₁ (Nat.add_comm _ _)))

/-- The formal variable `quote_A : V_A(a⁺, a⁻)`: negative ports are ordinary side outputs. -/
def Val.quote : (A : Ty) → Val A A.pos A.neg
  | .one => .unit
  | .bit => .bitw
  | .qreg k => .wire k
  | .tensor A B => .pair (quote A) (quote B) rfl rfl
  | .seq A B => seqIntro (.ret (quote A)) (.ret (quote B))
  | .arr A B => .formal A B

/-- Quote every variable of a context. -/
def Env.quote : (Γ : Ctx) → Env Γ (ctxCnt true Γ) (ctxCnt false Γ)
  | [] => .nil
  | A :: Γ => .cons (Val.quote A) (Env.quote Γ) rfl rfl

/-! ## Environment splitting and exchange

Physical lists are positional.  Splitting an environment along a context split and exchanging
variables are relabellings: they return the rearranged environment(s) together with the two
forward permutations that restore the outer order (`πi` on inputs, `πo` on side outputs). -/

/-- The result of splitting an environment. -/
structure SplitR (Γ₁ Γ₂ : Ctx) (n e : Nat) where
  {n₁ e₁ n₂ e₂ : Nat}
  ρ₁ : Env Γ₁ n₁ e₁
  ρ₂ : Env Γ₂ n₂ e₂
  hn : n₁ + n₂ = n
  he : e₁ + e₂ = e
  /-- Inputs in context order ↦ inputs of `ρ₁`, then of `ρ₂`. -/
  πi : Circ n
  /-- Sides of `ρ₁`, then of `ρ₂` ↦ sides in context order. -/
  πo : Circ e

/-- Split an environment along a context split. -/
def Env.split : {Γ Γ₁ Γ₂ : Ctx} → {n e : Nat} → Split Γ Γ₁ Γ₂ → Env Γ n e → SplitR Γ₁ Γ₂ n e
  | _, _, _, _, _, .nil, .nil => ⟨.nil, .nil, rfl, rfl, .id 0, .id 0⟩
  | _, _, _, _, _, .left s, .cons (n₁ := k) (e₁ := r) v ρ hn he =>
    let x := Env.split s ρ
    ⟨.cons v x.ρ₁ rfl rfl, x.ρ₂, by have := x.hn; omega, by have := x.he; omega,
      .par (.id k) x.πi hn, .par (.id r) x.πo he⟩
  | _, _, _, _, _, .right s, .cons (n₁ := k) (e₁ := r) v ρ hn he =>
    let x := Env.split s ρ
    ⟨x.ρ₁, .cons v x.ρ₂ rfl rfl, by have := x.hn; omega, by have := x.he; omega,
      .seq (.par (.id k) x.πi hn) (.par (.swap k x.n₁ rfl) (.id x.n₂) (by have := x.hn; omega)),
      .seq (.par (.swap x.e₁ r rfl) (.id x.e₂) (by have := x.he; omega)) (.par (.id r) x.πo he)⟩

/-- The result of exchanging an environment. -/
structure ExchR (Γ : Ctx) (n e : Nat) where
  ρ : Env Γ n e
  /-- Outer inputs ↦ inputs of `ρ`. -/
  πi : Circ n
  /-- Sides of `ρ` ↦ outer sides. -/
  πo : Circ e

/-- Reorder an environment along an exchange `Γ ≅ Δ` (for `exch : Term Γ → Term Δ`). -/
def Env.exch : {Γ Δ : Ctx} → {n e : Nat} → Exchange Γ Δ → Env Δ n e → ExchR Γ n e
  | _, _, _, _, .refl, ρ => ⟨ρ, .id _, .id _⟩
  | _, _, _, _, .swap,
      .cons (n₁ := nb) (e₁ := eb) vb (.cons (n₁ := na) (e₁ := ea) (n₂ := n') (e₂ := e') va ρ hn₁ he₁)
        hn he =>
    ⟨.cons va (.cons vb ρ rfl rfl) (by omega) (by omega),
      .par (.swap nb na rfl) (.id n') (by omega), .par (.swap ea eb rfl) (.id e') (by omega)⟩
  | _, _, _, _, .keep E, .cons (n₁ := k) (e₁ := r) v ρ hn he =>
    let x := Env.exch E ρ
    ⟨.cons v x.ρ hn he, .par (.id k) x.πi hn, .par (.id r) x.πo he⟩
  | _, _, _, _, .comp E₁ E₂, ρ =>
    let x₂ := Env.exch E₂ ρ
    let x₁ := Env.exch E₁ x₂.ρ
    ⟨x₁.ρ, .seq x₂.πi x₁.πi, .seq x₁.πo x₂.πo⟩

/-! ## Sizes (for statistics) -/

mutual
/-- Number of data nodes of a value. -/
def Val.size : Val A n e → Nat
  | .unit | .bitw | .wire _ | .prim _ | .castv .. | .formal .. => 1
  | .pair v₁ v₂ _ _ => v₁.size + v₂.size + 1
  | .seqv L R => L.size + R.size + 1
  | .lam _ _ ρ => ρ.size + 1
  | .exposed _ f _ => f.size + 1
/-- Number of data nodes of a plan. -/
def Plan.size : Plan A n e → Nat
  | .ret v => v.size + 1
  | .pre _ T | .post T _ | .keep _ T _ _ => T.size + 1
  | .case T₀ T₁ _ _ => T₀.size + T₁.size + 1
/-- Number of data nodes of an environment. -/
def Env.size : Env Γ n e → Nat
  | .nil => 1
  | .cons v ρ _ _ => v.size + ρ.size + 1
end

end Qif
