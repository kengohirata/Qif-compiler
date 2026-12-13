import Qif.Syntax

/-!
# `simplify`: pushing application into `mux`, then β (`docs/architecture-plan.md` §8.4)

* **R1 (mux push).** `letSeq s s' (mux sc c t e) (app (.left s₀) (var h) x) (var q)`
  ↦ `mux u c (t x) (e x)`: `let h ◁ q = Mux(c, t, e) in (h x ◁ q) → Mux(c, t x, e x)`.
  The two arm applications use the very same resources `x` (mux arms share their context).
* **R2 (β).** `app s (lam M) N ↦ M[N/0]`.
* **R3 (pair β).** `letPair s (pair s' M N) P ↦ P[M/0, N/1]`.

`simplify` repeats a bottom-up pass (at most 8 times) while candidate redexes remain.  Within a
pass, generated subtrees are not revisited, except for one β-step on each of the two arm
applications produced by R1.  A rewrite is kept only if the result has at
most `budget` nodes; otherwise the original subtree stays and is compiled by an ordinary cut, so
correctness never depends on the optimisation.

**Linear substitution** (`substAt`) is positional: the variable to replace is marked by a
`Split Δ [a] Δ'`, and the result context interleaves `Δ'` with the context `Γ₂` of the
substituted term as prescribed by a `Split Γ Δ' Γ₂`.  Inside a `mux`, a variable of the shared
arm context is replaced in **both** arms by the same term with the same resulting context: the
environment wires (`α`, `ζ`) of the substituted term are free variables and are never renumbered.
Every rule has a dedicated case (the closed leaves have no variable to substitute).

All functions are structurally recursive (the mode index is generalised and fixed by an equation),
so the kernel can evaluate them (`decide +kernel` on compiled programs).
-/

namespace Qif

namespace Split

/-- Transport along an identity split. -/
def transport : Split Δ₀ [] Δ' → Split Δ₀ A B → Split Δ' A B
  | .nil, s => s
  | .right q, .left s => .left (transport q s)
  | .right q, .right s => .right (transport q s)

/-- The exchange underlying an identity split. -/
def idExchAux : Split Δ₀ A Δ' → A = [] → Exchange Δ₀ Δ'
  | .nil, rfl => .refl
  | .right q, rfl => .keep (idExchAux q rfl)

/-- The exchange underlying an identity split. -/
abbrev idExch (q : Split Δ₀ [] Δ') : Exchange Δ₀ Δ' := idExchAux q rfl

/-- Bring the marked variable to the front. -/
def toFrontAux : Split Δ A Δ' → A = [a] → Exchange Δ (a :: Δ')
  | .left q, rfl => .keep (idExch q)
  | .right q, h => .comp (.keep (toFrontAux q h)) .swap

/-- Bring the marked variable to the front. -/
abbrev toFront (p : Split Δ [a] Δ') : Exchange Δ (a :: Δ') := toFrontAux p rfl

/-- Move the head of a suffix to the front. -/
def moveFront (x : Ty) (Γ₂ : Ctx) : (Γ₁ : Ctx) → Exchange (Γ₁ ++ x :: Γ₂) (x :: (Γ₁ ++ Γ₂))
  | [] => .refl
  | _ :: Γ₁ => .comp (.keep (moveFront x Γ₂ Γ₁)) .swap

/-- Merge the two sides of a split back into the split context. -/
def merge : Split Γ Γ₁ Γ₂ → Exchange (Γ₁ ++ Γ₂) Γ
  | .nil => .refl
  | .left s => .keep (merge s)
  | .right (a := x) (Γ₁ := Γ₁) (Γ₂ := Γ₂) s => .comp (moveFront x Γ₂ Γ₁) (.keep (merge s))

/-- Where a marked variable goes under a split. -/
inductive Loc (a : Ty) (Δ' Δ₁ Δ₂ : Ctx) : Type where
  | inl (Δ₁' : Ctx) (p : Split Δ₁ [a] Δ₁') (t : Split Δ' Δ₁' Δ₂)
  | inr (Δ₂' : Ctx) (p : Split Δ₂ [a] Δ₂') (t : Split Δ' Δ₁ Δ₂')

/-- Locate the marked variable `p` in the premises of `s`. -/
def locate : Split Δ [a] Δ' → Split Δ Δ₁ Δ₂ → Loc a Δ' Δ₁ Δ₂
  | .left q, .left s => .inl _ (.left (allRight _)) (transport q s)
  | .left q, .right s => .inr _ (.left (allRight _)) (transport q s)
  | .right q, .left s =>
    match locate q s with
    | .inl _ p t => .inl _ (.right p) (.left t)
    | .inr _ p t => .inr _ p (.left t)
  | .right q, .right s =>
    match locate q s with
    | .inl _ p t => .inl _ p (.right t)
    | .inr _ p t => .inr _ (.right p) (.right t)

/-- Result of re-associating two splits. -/
structure Rot (Γ A B Γ₂ : Ctx) where
  X : Ctx
  out : Split Γ X B
  inner : Split X A Γ₂

/-- `Γ = (A ⊕ B) ⊕ Γ₂ ⇒ Γ = (A ⊕ Γ₂) ⊕ B`. -/
def rotL : Split Γ Δ' Γ₂ → Split Δ' A B → Rot Γ A B Γ₂
  | .nil, .nil => ⟨[], .nil, .nil⟩
  | .left s, .left t => let r := rotL s t; ⟨_ :: r.X, .left r.out, .left r.inner⟩
  | .left s, .right t => let r := rotL s t; ⟨r.X, .right r.out, r.inner⟩
  | .right s, t => let r := rotL s t; ⟨_ :: r.X, .left r.out, .right r.inner⟩

/-- `Γ = (A ⊕ B) ⊕ Γ₂ ⇒ Γ = (B ⊕ Γ₂) ⊕ A`. -/
def rotR (s : Split Γ Δ' Γ₂) (t : Split Δ' A B) : Rot Γ B A Γ₂ := rotL s t.comm

end Split

namespace Exchange

/-- A marked variable pulled back through an exchange. -/
structure Pull (a : Ty) (Δ₀ Δ' : Ctx) where
  X : Ctx
  p : Split Δ₀ [a] X
  e : Exchange X Δ'

/-- Pull a marked variable of the target context back to the source context. -/
def pull : Exchange Δ₀ Δ → Split Δ [a] Δ' → Pull a Δ₀ Δ'
  | .refl, p => ⟨_, p, .refl⟩
  | .swap, .left q => ⟨_, .right (.left (Split.allRight _)), Split.idExch q⟩
  | .swap, .right (.left q) => ⟨_, .left (.right (Split.allRight _)), .keep (Split.idExch q)⟩
  | .swap, .right (.right q) => ⟨_, .right (.right q), .swap⟩
  | .keep e, .left q => ⟨_, .left (Split.allRight _), .comp e (Split.idExch q)⟩
  | .keep e, .right q => let r := pull e q; ⟨_, .right r.p, .keep r.e⟩
  | .comp e₁ e₂, p => let r₂ := pull e₂ p; let r₁ := pull e₁ r₂.p; ⟨_, r₁.p, .comp r₁.e r₂.e⟩

end Exchange

namespace Term

open Split

/-- The variable case of substitution: the marked position is the variable itself. -/
def substVar {b a : Ty} {Δ' Γ Γ₂ : Ctx} : Split [b] [a] Δ' → Term .q Γ₂ a → Split Γ Δ' Γ₂ →
    Term .q Γ b
  | .left .nil, N, s => N.castCtx (eq_of_nilLeft s)
  | .right q, _, _ => nomatch q

/-- Substitute `N : Γ₂ ⊢ a` for the variable marked by `p` in `M`; the result context is
given by `s`.  Generalised over the mode of `M` (fixed to `.q` by `hm`) for structural
recursion.  The patterns are disjoint (the closed leaves `unit`, `gate`, `inj`, `cast` have no
variable to substitute), so Lean derives an equation lemma for every rule. -/
def substAtM : {m : Mode} → {Δ Δ' Γ Γ₂ : Ctx} → {a b : Ty} → Split Δ [a] Δ' → Term m Δ b →
    m = .q → Term .q Γ₂ a → Split Γ Δ' Γ₂ → Term .q Γ b
  | _, _, _, _, _, _, _, p, .var _ _, rfl, N, s => substVar p N s
  | _, _, _, _, _, _, _, p, .unit, rfl, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .gate _, rfl, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .inj .., rfl, _, _ => nomatch p
  | _, _, _, _, _, _, _, p, .cast .., rfl, _, _ => nomatch p
  | _, _, _, _, Γ₂, _, _, p, .exch e M, rfl, N, s =>
    let r := e.pull p
    .exch (.comp (r.e.appendRight Γ₂) (merge s)) (substAtM r.p M rfl N (cat r.X Γ₂))
  | _, _, _, _, _, _, _, p, .lam M, rfl, N, s => .lam (substAtM (.right p) M rfl N (.left s))
  | _, _, _, _, _, _, _, p, .app s₁ f x, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .app r.out (substAtM p₁ f rfl N r.inner) x
    | .inr _ p₂ t => let r := rotR s t; .app r.out.comm f (substAtM p₂ x rfl N r.inner)
  | _, _, _, _, _, _, _, p, .pair s₁ f x, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .pair r.out (substAtM p₁ f rfl N r.inner) x
    | .inr _ p₂ t => let r := rotR s t; .pair r.out.comm f (substAtM p₂ x rfl N r.inner)
  | _, _, _, _, _, _, _, p, .seq s₁ f x, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .seq r.out (substAtM p₁ f rfl N r.inner) x
    | .inr _ p₂ t => let r := rotR s t; .seq r.out.comm f (substAtM p₂ x rfl N r.inner)
  | _, _, _, _, _, _, _, p, .letUnit s₁ f x, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .letUnit r.out (substAtM p₁ f rfl N r.inner) x
    | .inr _ p₂ t => let r := rotR s t; .letUnit r.out.comm f (substAtM p₂ x rfl N r.inner)
  | _, _, _, _, _, _, _, p, .letPair s₁ f x, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .letPair r.out (substAtM p₁ f rfl N r.inner) x
    | .inr _ p₂ t =>
      let r := rotR s t
      .letPair r.out.comm f (substAtM (.right (.right p₂)) x rfl N (.left (.left r.inner)))
  | _, _, _, _, _, _, _, p, .letSeq s₁ s₂ M₀ N₁ N₂, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ t => let r := rotL s t; .letSeq r.out s₂ (substAtM p₁ M₀ rfl N r.inner) N₁ N₂
    | .inr _ p₂ t =>
      let r := rotR s t
      match locate p₂ s₂ with
      | .inl _ pa t₂ =>
        let r₂ := rotL r.inner t₂
        .letSeq r.out.comm r₂.out M₀ (substAtM (.right pa) N₁ rfl N (.left r₂.inner)) N₂
      | .inr _ pb t₂ =>
        let r₂ := rotR r.inner t₂
        .letSeq r.out.comm r₂.out.comm M₀ N₁ (substAtM (.right pb) N₂ rfl N (.left r₂.inner))
  | _, _, _, _, _, _, _, p, .awaitQ h M, rfl, N, s => .awaitQ h (substAtM p M rfl N s)
  | _, _, _, _, _, _, _, p, .expose h M, rfl, N, s => .expose h (substAtM p M rfl N s)
  | _, _, _, _, _, _, _, p, .assocL M, rfl, N, s => .assocL (substAtM p M rfl N s)
  | _, _, _, _, _, _, _, p, .assocR M, rfl, N, s => .assocR (substAtM p M rfl N s)
  | _, _, _, _, _, _, _, p, .interch M, rfl, N, s => .interch (substAtM p M rfl N s)
  | _, _, _, _, _, _, _, p, .mux s₁ c t e, rfl, N, s =>
    match locate p s₁ with
    | .inl _ p₁ u => let r := rotL s u; .mux r.out (substAtM p₁ c rfl N r.inner) t e
    | .inr _ p₂ u =>
      let r := rotR s u
      .mux r.out.comm c (substAtM p₂ t rfl N r.inner) (substAtM p₂ e rfl N r.inner)

/-- Substitute `N` for the variable marked by `p` (Q-mode). -/
abbrev substAt (p : Split Δ [a] Δ') (M : Term .q Δ b) (N : Term .q Γ₂ a) (s : Split Γ Δ' Γ₂) :
    Term .q Γ b :=
  substAtM p M rfl N s

/-- `M[N/0]`. -/
def subst (s : Split Γ Γ₁ Γ₂) (M : Term .q (a :: Γ₁) b) (N : Term .q Γ₂ a) : Term .q Γ b :=
  substAt (.left (allRight Γ₁)) M N s

/-- R2: one β-step at the root if the function is a λ and the result fits the budget. -/
def beta (budget : Nat) (s : Split Γ Γ₁ Γ₂) (f : Term .q Γ₁ (.arr a b)) (x : Term .q Γ₂ a) :
    Term .q Γ b :=
  match f with
  | .lam M => let t := subst s M x; if t.size ≤ budget then t else .app s f x
  | f => .app s f x

/-- R1, last stage: the third premise must be the bound control `q`. -/
def pushMuxQ (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γx : Ctx} {a c d : Ty} (s : Split Γ Γ₁ Γ₂)
    (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q) (t e : Term .q Δ (.arr a c))
    (s₀ : Split Δ₁ [] Γx) (x : Term .q Γx a) : Term .q (Q :: Θ) d → Option (Term .q Γ (.seq c d))
  | .var _ _ =>
    let r := rotR s sc
    let v := r.inner.cast rfl rfl ((eq_of_nilRight s').symm.trans (eq_of_nilLeft s₀).symm)
    some (.mux r.out.comm cc (beta budget v t x) (beta budget v e x))
  | _ => none

/-- R1: the function of the second premise must be the bound `h`. -/
def pushMuxVar (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γx : Ctx} {a c d : Ty} (s : Split Γ Γ₁ Γ₂)
    (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q) (x : Term .q Γx a)
    (N₂ : Term .q (Q :: Θ) d) : {Γf : Ctx} → {A : Ty} →
    Term .q (A :: Γf) (.arr a c) → Term .q Δ A → Term .q Δ A → Split Δ₁ Γf Γx →
      Option (Term .q Γ (.seq c d))
  | _, _, .var _ _, t, e, s₀ => pushMuxQ budget s s' sc cc t e s₀ x N₂
  | _, _, _, _, _, _ => none

/-- R1: the second premise must be an application whose function uses the bound `h`. -/
def pushMuxSplit (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ Γf Γx : Ctx} {A a c d : Ty}
    (s : Split Γ Γ₁ Γ₂) (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q)
    (t e : Term .q Δ A) (f : Term .q Γf (.arr a c)) (x : Term .q Γx a) (N₂ : Term .q (Q :: Θ) d) :
    Split (A :: Δ₁) Γf Γx → Option (Term .q Γ (.seq c d))
  | .left s₀ => pushMuxVar budget s s' sc cc x N₂ f t e s₀
  | .right _ => none

/-- R1: the second premise must be an application `h x`. -/
def pushMuxArms (budget : Nat) {Γ Γ₁ Γ₂ Γ₀ Δ Δ₁ Θ : Ctx} {A c d : Ty} (s : Split Γ Γ₁ Γ₂)
    (s' : Split Γ₂ Δ₁ Θ) (sc : Split Γ₁ Γ₀ Δ) (cc : Term .q Γ₀ Q) (t e : Term .q Δ A)
    (N₂ : Term .q (Q :: Θ) d) : Term .q (A :: Δ₁) c → Option (Term .q Γ (.seq c d))
  | .app sp f x => pushMuxSplit budget s s' sc cc t e f x N₂ sp
  | _ => none

/-- R1, middle stage: the first premise must be a `mux`. -/
def pushMuxSeq (budget : Nat) {Γ Γ₁ Γ₂ Δ₁ Θ : Ctx} {A B c d : Ty} (s : Split Γ Γ₁ Γ₂)
    (s' : Split Γ₂ Δ₁ Θ) : Term .q Γ₁ (.seq A B) → Term .q (A :: Δ₁) c → Term .q (B :: Θ) d →
    Option (Term .q Γ (.seq c d))
  | .mux sc cc t e, N₁, N₂ => pushMuxArms budget s s' sc cc t e N₂ N₁
  | _, _, _ => none

/-- R1: `let h ◁ q = mux c t e in (h x ◁ q) ↦ mux c (t x) (e x)`, then β on both arms.
(Written as three one-level matches so that every match has equation lemmas.) -/
def pushMux? (budget : Nat) : {Γ : Ctx} → {b : Ty} → Term .q Γ b → Option (Term .q Γ b)
  | _, _, .letSeq s s' M N₁ N₂ => pushMuxSeq budget s s' M N₁ N₂
  | _, _, _ => none

/-- R3: `letPair s (pair s' M N) P ↦ P[M/0, N/1]`. -/
def pairBeta? : {Γ : Ctx} → {c : Ty} → Term .q Γ c → Option (Term .q Γ c)
  | _, _, .letPair (Γ₂ := Γ₂) s (.pair s' M N) P =>
    let r := rotR s s'
    some (subst r.out (substAt (.right (.left (allRight Γ₂))) P N (.left r.inner.comm)) M)
  | _, _, _ => none

/-- Keep a rewrite only if it fits the budget. -/
def within (budget : Nat) (t : Term .q Γ a) : Option (Term .q Γ a) → Term .q Γ a
  | some t' => if t'.size ≤ budget then t' else t
  | none => t

/-- The single bottom-up pass (generalised over the mode for structural recursion). -/
def simp1M (budget : Nat) : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q →
    Term .q Γ a
  | _, _, _, .app s f x, rfl => beta budget s (simp1M budget f rfl) (simp1M budget x rfl)
  | _, _, _, .letSeq s s' M N₁ N₂, rfl =>
    let t := Term.letSeq s s' (simp1M budget M rfl) (simp1M budget N₁ rfl) (simp1M budget N₂ rfl)
    within budget t (pushMux? budget t)
  | _, _, _, .exch e t, rfl => .exch e (simp1M budget t rfl)
  | _, _, _, .lam t, rfl => .lam (simp1M budget t rfl)
  | _, _, _, .pair s t u, rfl => .pair s (simp1M budget t rfl) (simp1M budget u rfl)
  | _, _, _, .seq s t u, rfl => .seq s (simp1M budget t rfl) (simp1M budget u rfl)
  | _, _, _, .letUnit s t u, rfl => .letUnit s (simp1M budget t rfl) (simp1M budget u rfl)
  | _, _, _, .letPair s t u, rfl =>
    let t := Term.letPair s (simp1M budget t rfl) (simp1M budget u rfl)
    within budget t (pairBeta? t)
  | _, _, _, .awaitQ h t, rfl => .awaitQ h (simp1M budget t rfl)
  | _, _, _, .expose h t, rfl => .expose h (simp1M budget t rfl)
  | _, _, _, .assocL t, rfl => .assocL (simp1M budget t rfl)
  | _, _, _, .assocR t, rfl => .assocR (simp1M budget t rfl)
  | _, _, _, .interch t, rfl => .interch (simp1M budget t rfl)
  | _, _, _, .mux s c t e, rfl =>
    .mux s (simp1M budget c rfl) (simp1M budget t rfl) (simp1M budget e rfl)
  | _, _, _, t, rfl => t

/-- Is the head a `λ`? -/
def isLam {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Bool
  | .lam _ => true
  | _ => false

/-- Is the head a tensor pair? -/
def isPair {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Bool
  | .pair .. => true
  | _ => false

/-- Is the head a `mux`? -/
def isMux {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Bool
  | .mux .. => true
  | _ => false

/-- Number of (candidate) redexes of R1–R3: `app (λ…) _`, `letPair (pair …) _`,
`letSeq (mux …) …`.  Used only to decide whether another pass can make progress. -/
def redexes {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Nat
  | .var .. | .unit | .gate _ | .inj .. | .cast .. | .meas | .bconst _ | .ket _ => 0
  | .exch _ t | .lam t | .awaitQ _ t | .expose _ t | .assocL t | .assocR t | .interch t
  | .embed _ _ t | .glob _ t | .cwhile _ _ t => t.redexes
  | .app _ f x => f.redexes + x.redexes + (if f.isLam then 1 else 0)
  | .letPair _ t u => t.redexes + u.redexes + (if t.isPair then 1 else 0)
  | .letSeq _ _ t u v => t.redexes + u.redexes + v.redexes + (if t.isMux then 1 else 0)
  | .pair _ t u | .letUnit _ t u | .seq _ t u => t.redexes + u.redexes
  | .mux _ t u v | .cif _ _ t u v => t.redexes + u.redexes + v.redexes

/-- Repeat the bottom-up pass while redexes remain (at most `fuel` passes): redexes created by
substitution, e.g. `(λh. h G) (λf. f x) ↦ (λf. f x) G ↦ G x`, are reduced by the next pass. -/
def simpLoop (budget : Nat) : Nat → Term .q Γ a → Term .q Γ a
  | 0, t => t
  | n + 1, t => if t.redexes = 0 then t else simpLoop budget n (simp1M budget t rfl)

end Term

/-- Type-preserving simplification (R1 mux push, R2 β, R3 pair β) with a size budget: bottom-up
passes, repeated (at most 8 times) while candidate redexes remain. -/
def simplify (budget : Nat := 4096) {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : Term .q Γ a :=
  Term.simpLoop budget 8 t

end Qif
