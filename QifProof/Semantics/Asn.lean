import QifProof.Linear.Basis
import Qif.Simplify
import Qif.Circuit.Ports

/-!
# Port assignments of types and contexts

The denotational semantics (`QifProof/Semantics/Pure.lean`) is a tensor: a derivation
`Γ ⊢ a` assigns an amplitude to every choice of basis states on **all** of its ports.

* `Asn a = Basis a⁺ × Basis a⁻` — a basis state of the positive and of the negative ports of `a`;
* `CAsn Γ` — one `Asn` per variable of `Γ`, in order (nested pairs).

Context splits act on context assignments by `Split.pl`, `Split.pr` (restriction to the two
premises) and `Split.join`; exchanges act by `Exchange.act` (pull-back).  This file proves how
these actions interact with the context surgery of `Qif/Simplify.lean` (`locate`, `rotL`,
`transport`, `merge`, `pull`, …): positional substitution is *semantically* just re-association
of the context assignment.  Finally `asum` / `csum` sum over all assignments.
-/

namespace Qif

/-- A port assignment of a type: a basis state of its positive and of its negative ports. -/
abbrev Asn (a : Ty) : Type := Basis (a.ports true) × Basis (a.ports false)

/-- A port assignment of a context: one `Asn` per variable, in order. -/
@[reducible] def CAsn : Ctx → Type
  | [] => Unit
  | a :: Γ => Asn a × CAsn Γ

namespace CAsn

/-- Decidable equality, by recursion on the context. -/
def decEq : (Γ : Ctx) → DecidableEq (CAsn Γ)
  | [] => fun _ _ => isTrue rfl
  | a :: Γ =>
    have : DecidableEq (CAsn Γ) := decEq Γ
    inferInstanceAs (DecidableEq (Asn a × CAsn Γ))

instance instDecidableEq {Γ : Ctx} : DecidableEq (CAsn Γ) := decEq Γ

/-- Transport along a context equality. -/
def cast {Γ Γ' : Ctx} (h : Γ = Γ') (ρ : CAsn Γ) : CAsn Γ' := h ▸ ρ

@[simp] theorem cast_rfl {Γ : Ctx} (ρ : CAsn Γ) : cast rfl ρ = ρ := rfl

@[simp] theorem cast_cast {Γ Γ' Γ'' : Ctx} (h : Γ = Γ') (h' : Γ' = Γ'') (ρ : CAsn Γ) :
    cast h' (cast h ρ) = cast (h.trans h') ρ := by
  subst h; subst h'; rfl

theorem cast_cons {a : Ty} {Γ Γ' : Ctx} (h : a :: Γ = a :: Γ') (x : Asn a) (ρ : CAsn Γ) :
    cast h (x, ρ) = (x, cast (List.cons.inj h).2 ρ) := by
  obtain ⟨_, h'⟩ := List.cons.inj h
  subst h'; rfl

theorem cast_self {Γ : Ctx} (h : Γ = Γ) (ρ : CAsn Γ) : cast h ρ = ρ := rfl

end CAsn

/-! ## Splits act on context assignments -/

namespace Split

/-- Restriction to the left premise. -/
def pl : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ → CAsn Γ → CAsn Γ₁
  | _, _, _, .nil, _ => ()
  | _, _, _, .left s, ρ => (ρ.1, pl s ρ.2)
  | _, _, _, .right s, ρ => pl s ρ.2

/-- Restriction to the right premise. -/
def pr : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ → CAsn Γ → CAsn Γ₂
  | _, _, _, .nil, _ => ()
  | _, _, _, .left s, ρ => pr s ρ.2
  | _, _, _, .right s, ρ => (ρ.1, pr s ρ.2)

/-- Interleave two assignments. -/
def join : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ → CAsn Γ₁ → CAsn Γ₂ → CAsn Γ
  | _, _, _, .nil, _, _ => ()
  | _, _, _, .left s, ρ₁, ρ₂ => (ρ₁.1, join s ρ₁.2 ρ₂)
  | _, _, _, .right s, ρ₁, ρ₂ => (ρ₂.1, join s ρ₁ ρ₂.2)

@[simp] theorem pl_nil (ρ : CAsn []) : pl .nil ρ = () := rfl
@[simp] theorem pr_nil (ρ : CAsn []) : pr .nil ρ = () := rfl
@[simp] theorem join_nil (ρ₁ ρ₂ : CAsn []) : join .nil ρ₁ ρ₂ = () := rfl
@[simp] theorem pl_left {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ : CAsn (a :: Γ)) :
    pl (.left s) ρ = (ρ.1, pl s ρ.2) := rfl
@[simp] theorem pl_right {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ : CAsn (a :: Γ)) :
    pl (.right s) ρ = pl s ρ.2 := rfl
@[simp] theorem pr_left {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ : CAsn (a :: Γ)) :
    pr (.left s) ρ = pr s ρ.2 := rfl
@[simp] theorem pr_right {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ : CAsn (a :: Γ)) :
    pr (.right s) ρ = (ρ.1, pr s ρ.2) := rfl
@[simp] theorem join_left {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ₁ : CAsn (a :: Γ₁)) (ρ₂ : CAsn Γ₂) :
    join (.left s) ρ₁ ρ₂ = (ρ₁.1, join s ρ₁.2 ρ₂) := rfl
@[simp] theorem join_right {a : Ty} (s : Split Γ Γ₁ Γ₂) (ρ₁ : CAsn Γ₁) (ρ₂ : CAsn (a :: Γ₂)) :
    join (.right s) ρ₁ ρ₂ = (ρ₂.1, join s ρ₁ ρ₂.2) := rfl

@[simp] theorem pl_join : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ₁ : CAsn Γ₁) → (ρ₂ : CAsn Γ₂) →
    pl s (join s ρ₁ ρ₂) = ρ₁
  | _, _, _, .nil, (), _ => rfl
  | _, _, _, .left s, (x, ρ₁), ρ₂ => by simp [pl_join s]
  | _, _, _, .right s, ρ₁, (x, ρ₂) => by simp [pl_join s]

@[simp] theorem pr_join : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ₁ : CAsn Γ₁) → (ρ₂ : CAsn Γ₂) →
    pr s (join s ρ₁ ρ₂) = ρ₂
  | _, _, _, .nil, _, () => rfl
  | _, _, _, .left s, (x, ρ₁), ρ₂ => by simp [pr_join s]
  | _, _, _, .right s, ρ₁, (x, ρ₂) => by simp [pr_join s]

@[simp] theorem join_pl_pr : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ : CAsn Γ) → join s (pl s ρ) (pr s ρ) = ρ
  | _, _, _, .nil, () => rfl
  | _, _, _, .left s, (x, ρ) => by simp [join_pl_pr s]
  | _, _, _, .right s, (x, ρ) => by simp [join_pl_pr s]

theorem join_inj (s : Split Γ Γ₁ Γ₂) {ρ₁ ρ₁' : CAsn Γ₁} {ρ₂ ρ₂' : CAsn Γ₂} :
    join s ρ₁ ρ₂ = join s ρ₁' ρ₂' ↔ ρ₁ = ρ₁' ∧ ρ₂ = ρ₂' := by
  constructor
  · intro h
    exact ⟨by rw [← pl_join s ρ₁ ρ₂, h, pl_join], by rw [← pr_join s ρ₁ ρ₂, h, pr_join]⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-! ### Derived splits -/

@[simp] theorem pl_comm : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ : CAsn Γ) → pl (comm s) ρ = pr s ρ
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, (x, ρ) => by simp [comm, pl_comm s]
  | _, _, _, .right s, (x, ρ) => by simp [comm, pl_comm s]

@[simp] theorem pr_comm : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ : CAsn Γ) → pr (comm s) ρ = pl s ρ
  | _, _, _, .nil, _ => rfl
  | _, _, _, .left s, (x, ρ) => by simp [comm, pr_comm s]
  | _, _, _, .right s, (x, ρ) => by simp [comm, pr_comm s]

@[simp] theorem join_comm : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ₁ : CAsn Γ₂) → (ρ₂ : CAsn Γ₁) →
    join (comm s) ρ₁ ρ₂ = join s ρ₂ ρ₁
  | _, _, _, .nil, _, _ => rfl
  | _, _, _, .left s, ρ₁, (x, ρ₂) => by simp [comm, join_comm s]
  | _, _, _, .right s, (x, ρ₁), ρ₂ => by simp [comm, join_comm s]

@[simp] theorem pr_allRight : (Γ : Ctx) → (ρ : CAsn Γ) → pr (allRight Γ) ρ = ρ
  | [], () => rfl
  | _ :: Γ, (x, ρ) => by simp [allRight, pr_allRight Γ]

@[simp] theorem join_allRight : (Γ : Ctx) → (u : CAsn []) → (ρ : CAsn Γ) → join (allRight Γ) u ρ = ρ
  | [], _, () => rfl
  | _ :: Γ, u, (x, ρ) => by simp [allRight, join_allRight Γ]

@[simp] theorem pl_allLeft : (Γ : Ctx) → (ρ : CAsn Γ) → pl (allLeft Γ) ρ = ρ
  | [], () => rfl
  | _ :: Γ, (x, ρ) => by simp [allLeft, pl_allLeft Γ]

@[simp] theorem join_allLeft : (Γ : Ctx) → (ρ : CAsn Γ) → (u : CAsn []) → join (allLeft Γ) ρ u = ρ
  | [], (), _ => rfl
  | _ :: Γ, (x, ρ), u => by simp [allLeft, join_allLeft Γ]

/-- The assignment of a concatenation. -/
abbrev cjoin (Γ₁ Γ₂ : Ctx) (ρ₁ : CAsn Γ₁) (ρ₂ : CAsn Γ₂) : CAsn (Γ₁ ++ Γ₂) := join (cat Γ₁ Γ₂) ρ₁ ρ₂

@[simp] theorem cat_nil_join (Γ₂ : Ctx) (u : CAsn []) (ρ : CAsn Γ₂) :
    join (cat [] Γ₂) u ρ = ρ := join_allRight Γ₂ u ρ

@[simp] theorem cat_cons_join {a : Ty} (Γ₁ Γ₂ : Ctx) (ρ₁ : CAsn (a :: Γ₁)) (ρ₂ : CAsn Γ₂) :
    join (cat (a :: Γ₁) Γ₂) ρ₁ ρ₂ = (ρ₁.1, join (cat Γ₁ Γ₂) ρ₁.2 ρ₂) := rfl

/-- Blockwise concatenation of splits acts blockwise. -/
theorem pl_append {Δ Δ₁ Δ₂ : Ctx} : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (t : Split Δ Δ₁ Δ₂) → (ρ : CAsn Γ) →
    (σ : CAsn Δ) →
    pl (append s t) (join (cat Γ Δ) ρ σ) = join (cat Γ₁ Δ₁) (pl s ρ) (pl t σ)
  | _, _, _, .nil, t, (), σ => by simp [append]
  | _, _, _, .left s, t, (x, ρ), σ => by simp [append, pl_append s t ρ σ]
  | _, _, _, .right s, t, (x, ρ), σ => by simp [append, pl_append s t ρ σ]

theorem pr_append {Δ Δ₁ Δ₂ : Ctx} : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (t : Split Δ Δ₁ Δ₂) → (ρ : CAsn Γ) →
    (σ : CAsn Δ) →
    pr (append s t) (join (cat Γ Δ) ρ σ) = join (cat Γ₂ Δ₂) (pr s ρ) (pr t σ)
  | _, _, _, .nil, t, (), σ => by simp [append]
  | _, _, _, .left s, t, (x, ρ), σ => by simp [append, pr_append s t ρ σ]
  | _, _, _, .right s, t, (x, ρ), σ => by simp [append, pr_append s t ρ σ]

theorem join_append {Δ Δ₁ Δ₂ : Ctx} : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (t : Split Δ Δ₁ Δ₂) →
    (ρ₁ : CAsn Γ₁) → (ρ₂ : CAsn Γ₂) → (σ₁ : CAsn Δ₁) → (σ₂ : CAsn Δ₂) →
    join (append s t) (join (cat Γ₁ Δ₁) ρ₁ σ₁) (join (cat Γ₂ Δ₂) ρ₂ σ₂) =
      join (cat Γ Δ) (join s ρ₁ ρ₂) (join t σ₁ σ₂)
  | _, _, _, .nil, t, (), (), σ₁, σ₂ => by simp [append]
  | _, _, _, .left s, t, (x, ρ₁), ρ₂, σ₁, σ₂ => by simp [append, join_append s t ρ₁ ρ₂ σ₁ σ₂]
  | _, _, _, .right s, t, ρ₁, (x, ρ₂), σ₁, σ₂ => by simp [append, join_append s t ρ₁ ρ₂ σ₁ σ₂]

theorem cat_pl (Γ₁ Γ₂ : Ctx) (ρ₁ : CAsn Γ₁) (ρ₂ : CAsn Γ₂) :
    pl (cat Γ₁ Γ₂) (join (cat Γ₁ Γ₂) ρ₁ ρ₂) = ρ₁ := pl_join _ _ _

/-- Transport along a split. -/
theorem pl_cast {Γ' Γ₁' Γ₂' : Ctx} (h : Γ = Γ') (h₁ : Γ₁ = Γ₁') (h₂ : Γ₂ = Γ₂')
    (s : Split Γ Γ₁ Γ₂) (ρ : CAsn Γ') :
    pl (s.cast h h₁ h₂) ρ = CAsn.cast h₁ (pl s (CAsn.cast h.symm ρ)) := by
  subst h; subst h₁; subst h₂; rfl

theorem pr_cast {Γ' Γ₁' Γ₂' : Ctx} (h : Γ = Γ') (h₁ : Γ₁ = Γ₁') (h₂ : Γ₂ = Γ₂')
    (s : Split Γ Γ₁ Γ₂) (ρ : CAsn Γ') :
    pr (s.cast h h₁ h₂) ρ = CAsn.cast h₂ (pr s (CAsn.cast h.symm ρ)) := by
  subst h; subst h₁; subst h₂; rfl

theorem join_cast {Γ' Γ₁' Γ₂' : Ctx} (h : Γ = Γ') (h₁ : Γ₁ = Γ₁') (h₂ : Γ₂ = Γ₂')
    (s : Split Γ Γ₁ Γ₂) (ρ₁ : CAsn Γ₁') (ρ₂ : CAsn Γ₂') :
    join (s.cast h h₁ h₂) ρ₁ ρ₂ = CAsn.cast h (join s (CAsn.cast h₁.symm ρ₁) (CAsn.cast h₂.symm ρ₂)) := by
  subst h; subst h₁; subst h₂; rfl

/-- A split with an empty left side is a cast. -/
theorem pr_nilLeft : (s : Split Γ [] Γ₂) → (ρ : CAsn Γ) → pr s ρ = CAsn.cast (eq_of_nilLeft s).symm ρ
  | .nil, () => rfl
  | .right s, (x, ρ) => by
    rw [pr_right, pr_nilLeft s ρ, CAsn.cast_cons]

theorem join_nilLeft : (s : Split Γ [] Γ₂) → (u : CAsn []) → (ρ : CAsn Γ₂) →
    join s u ρ = CAsn.cast (eq_of_nilLeft s) ρ
  | .nil, _, () => rfl
  | .right s, u, (x, ρ) => by
    rw [join_right, join_nilLeft s u ρ, CAsn.cast_cons]

/-- A split with an empty right side is a cast. -/
theorem pl_nilRight : (s : Split Γ Γ₁ []) → (ρ : CAsn Γ) → pl s ρ = CAsn.cast (eq_of_nilRight s).symm ρ
  | .nil, () => rfl
  | .left s, (x, ρ) => by
    rw [pl_left, pl_nilRight s ρ, CAsn.cast_cons]

theorem join_nilRight : (s : Split Γ Γ₁ []) → (ρ : CAsn Γ₁) → (u : CAsn []) →
    join s ρ u = CAsn.cast (eq_of_nilRight s) ρ
  | .nil, (), _ => rfl
  | .left s, (x, ρ), u => by
    rw [join_left, join_nilRight s ρ u, CAsn.cast_cons]

/-! ### The context surgery of positional substitution -/

theorem transport_pl {Δ₀ Δ' A B : Ctx} : (q : Split Δ₀ [] Δ') → (s : Split Δ₀ A B) → (δ : CAsn Δ') →
    pl (transport q s) δ = pl s (join q () δ)
  | .nil, _, () => rfl
  | .right q, .left s, (x, δ) => by simp [transport, transport_pl q s δ]
  | .right q, .right s, (x, δ) => by simp [transport, transport_pl q s δ]

theorem transport_pr {Δ₀ Δ' A B : Ctx} : (q : Split Δ₀ [] Δ') → (s : Split Δ₀ A B) → (δ : CAsn Δ') →
    pr (transport q s) δ = pr s (join q () δ)
  | .nil, _, () => rfl
  | .right q, .left s, (x, δ) => by simp [transport, transport_pr q s δ]
  | .right q, .right s, (x, δ) => by simp [transport, transport_pr q s δ]

/-- What `locate` means semantically. -/
def Loc.Sem {a : Ty} {Δ Δ' Δ₁ Δ₂ : Ctx} (p : Split Δ [a] Δ') (s : Split Δ Δ₁ Δ₂) :
    Loc a Δ' Δ₁ Δ₂ → Prop
  | .inl _ p₁ t => ∀ (α : CAsn [a]) (δ : CAsn Δ'),
      pl s (join p α δ) = join p₁ α (pl t δ) ∧ pr s (join p α δ) = pr t δ
  | .inr _ p₂ t => ∀ (α : CAsn [a]) (δ : CAsn Δ'),
      pl s (join p α δ) = pl t δ ∧ pr s (join p α δ) = join p₂ α (pr t δ)

theorem locate_sem {a : Ty} : {Δ Δ' Δ₁ Δ₂ : Ctx} → (p : Split Δ [a] Δ') → (s : Split Δ Δ₁ Δ₂) →
    Loc.Sem p s (locate p s)
  | _, _, _, _, .left q, .left s => by
    simp only [locate, Loc.Sem]
    intro α δ
    exact ⟨by simp [transport_pl], by simp [transport_pr]⟩
  | _, _, _, _, .left q, .right s => by
    simp only [locate, Loc.Sem]
    intro α δ
    exact ⟨by simp [transport_pl], by simp [transport_pr]⟩
  | _, _, _, _, .right q, .left s => by
    have ih := locate_sem q s
    simp only [locate]
    rcases hL : locate q s with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩ <;> rw [hL] at ih <;>
      simp only [Loc.Sem] at ih ⊢ <;> intro α δ <;> obtain ⟨h1, h2⟩ := ih α δ.2 <;>
      exact ⟨by simp [h1], by simp [h2]⟩
  | _, _, _, _, .right q, .right s => by
    have ih := locate_sem q s
    simp only [locate]
    rcases hL : locate q s with ⟨_, p₁, t⟩ | ⟨_, p₂, t⟩ <;> rw [hL] at ih <;>
      simp only [Loc.Sem] at ih ⊢ <;> intro α δ <;> obtain ⟨h1, h2⟩ := ih α δ.2 <;>
      exact ⟨by simp [h1], by simp [h2]⟩

theorem locate_inl {a : Ty} {Δ Δ' Δ₁ Δ₂ Δ₁' : Ctx} {p : Split Δ [a] Δ'} {s : Split Δ Δ₁ Δ₂}
    {p₁ : Split Δ₁ [a] Δ₁'} {t : Split Δ' Δ₁' Δ₂} (h : locate p s = .inl Δ₁' p₁ t)
    (α : CAsn [a]) (δ : CAsn Δ') :
    pl s (join p α δ) = join p₁ α (pl t δ) ∧ pr s (join p α δ) = pr t δ := by
  have := locate_sem p s
  rw [h] at this
  exact this α δ

theorem locate_inr {a : Ty} {Δ Δ' Δ₁ Δ₂ Δ₂' : Ctx} {p : Split Δ [a] Δ'} {s : Split Δ Δ₁ Δ₂}
    {p₂ : Split Δ₂ [a] Δ₂'} {t : Split Δ' Δ₁ Δ₂'} (h : locate p s = .inr Δ₂' p₂ t)
    (α : CAsn [a]) (δ : CAsn Δ') :
    pl s (join p α δ) = pl t δ ∧ pr s (join p α δ) = join p₂ α (pr t δ) := by
  have := locate_sem p s
  rw [h] at this
  exact this α δ

/-- Re-association `(A ⊕ B) ⊕ Γ₂ ⇒ (A ⊕ Γ₂) ⊕ B` is semantically trivial. -/
theorem rotL_sem {A B : Ctx} : {Γ Δ' Γ₂ : Ctx} → (s : Split Γ Δ' Γ₂) → (t : Split Δ' A B) →
    (ρ : CAsn Γ) →
    pl (rotL s t).inner (pl (rotL s t).out ρ) = pl t (pl s ρ) ∧
    pr (rotL s t).inner (pl (rotL s t).out ρ) = pr s ρ ∧
    pr (rotL s t).out ρ = pr t (pl s ρ)
  | _, _, _, .nil, .nil, () => ⟨rfl, rfl, rfl⟩
  | _, _, _, .left s, .left t, (x, ρ) => by
    obtain ⟨h1, h2, h3⟩ := rotL_sem s t ρ
    show (x, pl (rotL s t).inner (pl (rotL s t).out ρ)) = (x, pl t (pl s ρ)) ∧
      pr (rotL s t).inner (pl (rotL s t).out ρ) = pr s ρ ∧ pr (rotL s t).out ρ = pr t (pl s ρ)
    rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
  | _, _, _, .left s, .right t, (x, ρ) => by
    obtain ⟨h1, h2, h3⟩ := rotL_sem s t ρ
    show pl (rotL s t).inner (pl (rotL s t).out ρ) = pl t (pl s ρ) ∧
      pr (rotL s t).inner (pl (rotL s t).out ρ) = pr s ρ ∧
      (x, pr (rotL s t).out ρ) = (x, pr t (pl s ρ))
    rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩
  | _, _, _, .right s, t, (x, ρ) => by
    obtain ⟨h1, h2, h3⟩ := rotL_sem s t ρ
    show pl (rotL s t).inner (pl (rotL s t).out ρ) = pl t (pl s ρ) ∧
      (x, pr (rotL s t).inner (pl (rotL s t).out ρ)) = (x, pr s ρ) ∧
      pr (rotL s t).out ρ = pr t (pl s ρ)
    rw [h1, h2, h3]; exact ⟨rfl, rfl, rfl⟩

/-- `rotR`: `(A ⊕ B) ⊕ Γ₂ ⇒ (B ⊕ Γ₂) ⊕ A`. -/
theorem rotR_sem {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B) (ρ : CAsn Γ) :
    pl (rotR s t).inner (pl (rotR s t).out ρ) = pr t (pl s ρ) ∧
    pr (rotR s t).inner (pl (rotR s t).out ρ) = pr s ρ ∧
    pr (rotR s t).out ρ = pl t (pl s ρ) := by
  have := rotL_sem s t.comm ρ
  simp only [pl_comm, pr_comm] at this
  exact this

@[simp] theorem rotR_inner_pl {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pl (rotR s t).inner (pl (rotR s t).out ρ) = pr t (pl s ρ) := (rotR_sem s t ρ).1
@[simp] theorem rotR_inner_pr {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pr (rotR s t).inner (pl (rotR s t).out ρ) = pr s ρ := (rotR_sem s t ρ).2.1
@[simp] theorem rotR_out_pr {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pr (rotR s t).out ρ = pl t (pl s ρ) := (rotR_sem s t ρ).2.2
@[simp] theorem rotL_inner_pl {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pl (rotL s t).inner (pl (rotL s t).out ρ) = pl t (pl s ρ) := (rotL_sem s t ρ).1
@[simp] theorem rotL_inner_pr {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pr (rotL s t).inner (pl (rotL s t).out ρ) = pr s ρ := (rotL_sem s t ρ).2.1
@[simp] theorem rotL_out_pr {A B Γ Δ' Γ₂ : Ctx} (s : Split Γ Δ' Γ₂) (t : Split Δ' A B)
    (ρ : CAsn Γ) : pr (rotL s t).out ρ = pr t (pl s ρ) := (rotL_sem s t ρ).2.2

end Split

/-! ## Exchanges act by pull-back -/

namespace Exchange

/-- Pull an assignment of the target context back to the source context. -/
def act : {Γ Δ : Ctx} → Exchange Γ Δ → CAsn Δ → CAsn Γ
  | _, _, .refl, ρ => ρ
  | _, _, .swap, ρ => (ρ.2.1, (ρ.1, ρ.2.2))
  | _, _, .keep e, ρ => (ρ.1, act e ρ.2)
  | _, _, .comp e₁ e₂, ρ => act e₁ (act e₂ ρ)

@[simp] theorem act_refl {Γ : Ctx} (ρ : CAsn Γ) : act (.refl : Exchange Γ Γ) ρ = ρ := rfl
@[simp] theorem act_swap {a b : Ty} {Γ : Ctx} (ρ : CAsn (b :: a :: Γ)) :
    act (.swap : Exchange (a :: b :: Γ) _) ρ = (ρ.2.1, (ρ.1, ρ.2.2)) := rfl
@[simp] theorem act_keep {a : Ty} {Γ Δ : Ctx} (e : Exchange Γ Δ) (ρ : CAsn (a :: Δ)) :
    act (.keep e : Exchange (a :: Γ) _) ρ = (ρ.1, act e ρ.2) := rfl
@[simp] theorem act_comp {Γ Δ Θ : Ctx} (e₁ : Exchange Γ Δ) (e₂ : Exchange Δ Θ) (ρ : CAsn Θ) :
    act (.comp e₁ e₂) ρ = act e₁ (act e₂ ρ) := rfl

theorem idExchAux_act {A : Ctx} : {Δ₀ Δ' : Ctx} → (q : Split Δ₀ A Δ') → (h : A = []) →
    (u : CAsn A) → (δ : CAsn Δ') → act (Split.idExchAux q h) δ = Split.join q u δ
  | _, _, .nil, rfl, _, () => rfl
  | _, _, .right q, rfl, u, (x, δ) => by
    simp only [Split.idExchAux, act_keep, Split.join_right, idExchAux_act q rfl u δ]
  | _, _, .left _, h, _, _ => nomatch h

@[simp] theorem idExch_act {Δ₀ Δ' : Ctx} (q : Split Δ₀ [] Δ') (δ : CAsn Δ') :
    act (Split.idExch q) δ = Split.join q () δ :=
  idExchAux_act q rfl () δ

theorem moveFront_act {x : Ty} (Γ₂ : Ctx) : (Γ₁ : Ctx) → (y : Asn x) → (ρ₁ : CAsn Γ₁) →
    (ρ₂ : CAsn Γ₂) →
    act (Split.moveFront x Γ₂ Γ₁) (y, Split.join (Split.cat Γ₁ Γ₂) ρ₁ ρ₂) =
      Split.join (Split.cat Γ₁ (x :: Γ₂)) ρ₁ (y, ρ₂)
  | [], y, (), ρ₂ => by simp [Split.moveFront]
  | _ :: Γ₁, y, (z, ρ₁), ρ₂ => by
    simp only [Split.moveFront, act_comp, act_swap, Split.cat_cons_join, act_keep]
    rw [moveFront_act Γ₂ Γ₁ y ρ₁ ρ₂]

theorem merge_act : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (ρ : CAsn Γ) →
    act (Split.merge s) ρ = Split.join (Split.cat Γ₁ Γ₂) (s.pl ρ) (s.pr ρ)
  | _, _, _, .nil, () => rfl
  | _, _, _, .left s, (x, ρ) => by simp [Split.merge, merge_act s ρ]
  | _, _, _, .right s, (x, ρ) => by
    simp only [Split.merge, act_comp, act_keep, Split.pl_right, Split.pr_right]
    rw [merge_act s ρ, moveFront_act]

theorem appendRight_act (E : Ctx) : {Γ Δ : Ctx} → (e : Exchange Γ Δ) → (ρ : CAsn Δ) →
    (σ : CAsn E) →
    act (e.appendRight E) (Split.join (Split.cat Δ E) ρ σ) = Split.join (Split.cat Γ E) (act e ρ) σ
  | _, _, .refl, ρ, σ => rfl
  | _, _, .swap, (y, (x, ρ)), σ => rfl
  | _, _, .keep e, (x, ρ), σ => by
    simp only [appendRight, act_keep, Split.cat_cons_join]
    rw [appendRight_act E e ρ σ]
  | _, _, .comp e₁ e₂, ρ, σ => by
    simp only [appendRight, act_comp]
    rw [appendRight_act E e₂ ρ σ, appendRight_act E e₁]

/-- Pulling a marked variable back through an exchange. -/
theorem pull_act {a : Ty} : {Δ₀ Δ Δ' : Ctx} → (e : Exchange Δ₀ Δ) → (p : Split Δ [a] Δ') →
    (α : CAsn [a]) → (δ : CAsn Δ') →
    act e (Split.join p α δ) = Split.join (e.pull p).p α (act (e.pull p).e δ)
  | _, _, _, .refl, p, α, δ => rfl
  | _, _, _, .swap, .left q, (x, ()), δ => by
    show _ = Split.join (.right (.left (Split.allRight _))) (x, ()) (act (Split.idExch q) δ)
    rw [idExch_act]
    simp only [Split.join_left, Split.join_right, act_swap, Split.join_allRight]
  | _, _, _, .swap, .right (.left q), (x, ()), δ => by
    show _ = Split.join (.left (.right (Split.allRight _))) (x, ())
      (act (.keep (Split.idExch q)) δ)
    rw [act_keep, idExch_act]
    simp only [Split.join_left, Split.join_right, act_swap, Split.join_allRight]
  | _, _, _, .swap, .right (.right q), α, δ => rfl
  | _, _, _, .keep e, .left q, (x, ()), δ => by
    show _ = Split.join (.left (Split.allRight _)) (x, ()) (act (.comp e (Split.idExch q)) δ)
    rw [act_comp, idExch_act]
    simp only [Split.join_left, act_keep, Split.join_allRight]
  | _, _, _, .keep e, .right q, α, δ => by
    show _ = Split.join (.right (e.pull q).p) α (act (.keep (e.pull q).e) δ)
    simp only [act_keep, Split.join_right]
    rw [pull_act e q α δ.2]
  | _, _, _, .comp e₁ e₂, p, α, δ => by
    show _ = Split.join (e₁.pull (e₂.pull p).p).p α
      (act (.comp (e₁.pull (e₂.pull p).p).e (e₂.pull p).e) δ)
    rw [act_comp, act_comp, pull_act e₂ p α δ, pull_act e₁ _ α]

end Exchange

/-! ## Sums over assignments -/

section Sums
variable {K : Type} [Lean.Grind.CommRing K]

/-- `Σ` over the port assignments of a type. -/
def asum (a : Ty) (f : Asn a → K) : K :=
  bsum (a.ports true) (fun p => bsum (a.ports false) (fun n => f (p, n)))

/-- `Σ` over the assignments of a context. -/
def csum : (Γ : Ctx) → (CAsn Γ → K) → K
  | [], f => f ()
  | a :: Γ, f => asum a (fun x => csum Γ (fun ρ => f (x, ρ)))

theorem asum_congr {a : Ty} {f g : Asn a → K} (h : ∀ x, f x = g x) : asum a f = asum a g := by
  rw [show f = g from funext h]

theorem asum_add (a : Ty) (f g : Asn a → K) :
    asum a (fun x => f x + g x) = asum a f + asum a g := by
  simp only [asum]
  rw [← bsum_add]
  exact bsum_congr fun p => bsum_add _ _ _

theorem asum_mul_left (c : K) (a : Ty) (f : Asn a → K) :
    c * asum a f = asum a (fun x => c * f x) := by
  simp only [asum]
  rw [bsum_mul_left]
  exact bsum_congr fun p => bsum_mul_left _ _ _

theorem asum_mul_right (c : K) (a : Ty) (f : Asn a → K) :
    asum a f * c = asum a (fun x => f x * c) := by
  simp only [asum]
  rw [bsum_mul_right]
  exact bsum_congr fun p => bsum_mul_right _ _ _

@[simp] theorem asum_zero (a : Ty) : asum a (fun _ => (0 : K)) = 0 := by
  simp [asum]

/-- An assignment sum is a sum over the concatenated ports. -/
theorem asum_eq_bsum (a : Ty) (f : Asn a → K) :
    asum a f = bsum (a.ports true ++ a.ports false) (fun z => f (Basis.split z)) := by
  rw [bsum_append]; simp [asum]

theorem asum_comm (a b : Ty) (f : Asn a → Asn b → K) :
    asum a (fun x => asum b (fun y => f x y)) = asum b (fun y => asum a (fun x => f x y)) := by
  simp only [asum_eq_bsum]
  exact bsum_comm _ _ _

/-- Kronecker delta over assignments. -/
@[simp] theorem asum_ite_eq (a : Ty) (x₀ : Asn a) (f : Asn a → K) :
    asum a (fun x => if x = x₀ then f x else 0) = f x₀ := by
  obtain ⟨p₀, n₀⟩ := x₀
  simp only [asum, Prod.mk.injEq]
  have : ∀ p : Basis (a.ports true), bsum (a.ports false) (fun n =>
      if p = p₀ ∧ n = n₀ then f (p, n) else 0) = if p = p₀ then f (p, n₀) else 0 := by
    intro p
    by_cases hp : p = p₀
    · subst hp; simp
    · simp [hp]
  rw [bsum_congr this, bsum_ite_eq]

@[simp] theorem asum_ite_eq' (a : Ty) (x₀ : Asn a) (f : Asn a → K) :
    asum a (fun x => if x₀ = x then f x else 0) = f x₀ := by
  have : (fun x => if x₀ = x then f x else 0) = (fun x => if x = x₀ then f x else 0) := by
    funext x; by_cases h : x = x₀
    · simp [h]
    · simp [h, Ne.symm h]
  rw [this, asum_ite_eq]

theorem csum_congr {Γ : Ctx} {f g : CAsn Γ → K} (h : ∀ ρ, f ρ = g ρ) : csum Γ f = csum Γ g := by
  rw [show f = g from funext h]

theorem csum_add : (Γ : Ctx) → (f g : CAsn Γ → K) →
    csum Γ (fun ρ => f ρ + g ρ) = csum Γ f + csum Γ g
  | [], _, _ => rfl
  | a :: Γ, f, g => by
    simp only [csum]
    rw [← asum_add]
    exact asum_congr fun x => csum_add Γ _ _

theorem csum_mul_left (c : K) : (Γ : Ctx) → (f : CAsn Γ → K) →
    c * csum Γ f = csum Γ (fun ρ => c * f ρ)
  | [], _ => rfl
  | a :: Γ, f => by
    simp only [csum]
    rw [asum_mul_left]
    exact asum_congr fun x => csum_mul_left c Γ _

theorem csum_mul_right (c : K) : (Γ : Ctx) → (f : CAsn Γ → K) →
    csum Γ f * c = csum Γ (fun ρ => f ρ * c)
  | [], _ => rfl
  | a :: Γ, f => by
    simp only [csum]
    rw [asum_mul_right]
    exact asum_congr fun x => csum_mul_right c Γ _

theorem csum_asum_comm (b : Ty) : (Γ : Ctx) → (f : CAsn Γ → Asn b → K) →
    csum Γ (fun ρ => asum b (fun y => f ρ y)) = asum b (fun y => csum Γ (fun ρ => f ρ y))
  | [], _ => rfl
  | a :: Γ, f => by
    simp only [csum]
    rw [asum_congr fun x => csum_asum_comm b Γ (fun ρ y => f (x, ρ) y), asum_comm]

theorem csum_comm (Γ Δ : Ctx) (f : CAsn Γ → CAsn Δ → K) :
    csum Γ (fun ρ => csum Δ (fun σ => f ρ σ)) = csum Δ (fun σ => csum Γ (fun ρ => f ρ σ)) := by
  induction Γ with
  | nil => rfl
  | cons a Γ ih =>
    simp only [csum]
    rw [asum_congr fun x => ih (fun ρ σ => f (x, ρ) σ)]
    rw [← csum_asum_comm]

/-- Sums over a context factor along every split. -/
theorem csum_split : {Γ Γ₁ Γ₂ : Ctx} → (s : Split Γ Γ₁ Γ₂) → (f : CAsn Γ → K) →
    csum Γ f = csum Γ₁ (fun ρ₁ => csum Γ₂ (fun ρ₂ => f (s.join ρ₁ ρ₂)))
  | _, _, _, .nil, f => rfl
  | _, _, _, .left s, f => by
    simp only [csum]
    exact asum_congr fun x => csum_split s _
  | _, _, _, .right (a := a) (Γ₁ := Γ₁) s, f => by
    simp only [csum]
    rw [asum_congr fun x => csum_split s (fun ρ => f (x, ρ))]
    rw [← csum_asum_comm]
    rfl

@[simp] theorem csum_ite_eq : (Γ : Ctx) → (ρ₀ : CAsn Γ) → (f : CAsn Γ → K) →
    csum Γ (fun ρ => if ρ = ρ₀ then f ρ else 0) = f ρ₀
  | [], (), f => by simp [csum]
  | a :: Γ, (x₀, ρ₀), f => by
    simp only [csum, Prod.mk.injEq]
    have : ∀ x : Asn a, csum Γ (fun ρ => if x = x₀ ∧ ρ = ρ₀ then f (x, ρ) else 0) =
        if x = x₀ then f (x, ρ₀) else 0 := by
      intro x
      by_cases hx : x = x₀
      · subst hx; simpa using csum_ite_eq Γ ρ₀ (fun ρ => f (x, ρ))
      · simp only [hx, false_and, ite_false]
        exact csum_zero Γ
    rw [asum_congr this, asum_ite_eq]
where
  csum_zero : (Γ : Ctx) → csum Γ (fun _ => (0 : K)) = 0
    | [] => rfl
    | a :: Γ => by simp only [csum, csum_zero Γ, asum_zero]

theorem csum_cast {Γ Γ' : Ctx} (h : Γ = Γ') (f : CAsn Γ' → K) :
    csum Γ' f = csum Γ (fun ρ => f (CAsn.cast h ρ)) := by
  subst h; rfl

end Sums

end Qif
