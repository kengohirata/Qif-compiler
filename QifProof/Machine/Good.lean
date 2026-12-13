import QifProof.Machine.Spec

/-!
# Termination: the logical relation (`docs/seq-progress.tex` pp. 10–11)

`GoodV A v` is defined by recursion on the type:

* base types: every value;
* `A ⊗ B`: both components good;
* `A ◁ B`: both stages are good plans (every return leaf good);
* `A ⊸ B`: applied to any good argument, the application **terminates** with a good plan.

`PAll P T` says every return leaf of `T` satisfies `P`.  The lemmas are those of the tex:

* `bind_good` (binding), `split_good` (splitting), `quote_read` (the boundary lemma: quotes
  are good and good values are readable), `exposed_good`, and
* `fundamental`: every injection-free term evaluates, under a good environment, to a good plan.

Consequently `normalize t` **terminates** for every pure derivation (`normalize_runs`).
-/

namespace Qif

/-- `Runs.call` with the reply inferred from the subcall's run. -/
theorem Runs.call' {α : Type} {c : Cmd} {k : c.Reply → Prog α} {r : c.Reply} {a : α}
    (h₁ : Runs c.rule r) (h₂ : Runs (k r) a) : Runs (.call c k) a :=
  .call c k r a h₁ h₂

/-- Every return leaf of a plan satisfies `P`. -/
inductive PAll {A : Ty} (P : ∀ {n e : Nat}, Val A n e → Prop) : ∀ {n e : Nat}, Plan A n e → Prop
  | ret {n e : Nat} {v : Val A n e} : P v → PAll P (.ret v)
  | pre {n e : Nat} {Q : Circ n} {T : Plan A n e} : PAll P T → PAll P (.pre Q T)
  | post {n e : Nat} {T : Plan A n e} {Q : Circ e} : PAll P T → PAll P (.post T Q)
  | keep {n e n' e' k : Nat} {T : Plan A n e} {hn : n + k = n'} {he : e + k = e'} :
      PAll P T → PAll P (.keep k T hn he)
  | case {n e n' e' : Nat} {T₀ T₁ : Plan A n e} {hn : n + 1 = n'} {he : e + 1 = e'} :
      PAll P T₀ → PAll P T₁ → PAll P (.case T₀ T₁ hn he)

theorem PAll.cast {A : Ty} {P : ∀ {n e : Nat}, Val A n e → Prop} {n e n' e' : Nat}
    {T : Plan A n e} (h₁ : n = n') (h₂ : e = e') (h : PAll P T) : PAll P (T.cast h₁ h₂) := by
  subst h₁; subst h₂; exact h

/-- **The logical relation** on values, by recursion on the type. -/
def GoodV : (A : Ty) → {n e : Nat} → Val A n e → Prop
  | .one, _, _, _ => True
  | .bit, _, _, _ => True
  | .qreg _, _, _, _ => True
  | .tensor A B, _, _, v => match v with
    | .pair v₁ v₂ _ _ => GoodV A v₁ ∧ GoodV B v₂
  | .seq A B, _, _, v => match v with
    | .seqv L R => PAll (GoodV A) L ∧ PAll (GoodV B) R
  | .arr A B, n, e, f => ∀ {d r : Nat} (u : Val A d r), GoodV A u →
      ∃ T : Plan B (d + n) (r + e), Runs (Cmd.ap f u).rule T ∧ PAll (GoodV B) T

/-- Good plans. -/
abbrev GoodP {A : Ty} {n e : Nat} (T : Plan A n e) : Prop := PAll (GoodV A) T

/-- Good environments. -/
inductive EnvGood : ∀ {Γ : Ctx} {n e : Nat}, Env Γ n e → Prop
  | nil : EnvGood .nil
  | cons {A : Ty} {Γ : Ctx} {n₁ e₁ n₂ e₂ n e : Nat} {v : Val A n₁ e₁} {ρ : Env Γ n₂ e₂}
      {hn : n₁ + n₂ = n} {he : e₁ + e₂ = e} : GoodV A v → EnvGood ρ → EnvGood (.cons v ρ hn he)

/-- A client is good if it terminates with a good plan on every good value. -/
def ClientGood {A B : Ty} {d f : Nat} (κ : Client A B d f) : Prop :=
  ∀ {n e : Nat} (v : Val A n e), GoodV A v →
    ∃ T : Plan B (n + d) (e + f), Runs (Cmd.invoke κ v).rule T ∧ GoodP T

/-! ## Binding and splitting -/

/-- **Binding lemma**: a good client binds into a good plan. -/
theorem bind_good {A B : Ty} {d f : Nat} {κ : Client A B d f} (hκ : ClientGood κ) :
    ∀ {n e : Nat} {T : Plan A n e}, GoodP T →
      ∃ T' : Plan B (n + d) (e + f), Runs (Cmd.bind T κ).rule T' ∧ GoodP T' := by
  intro n e T hT
  induction hT with
  | ret hv =>
    obtain ⟨T', h₁, h₂⟩ := hκ _ hv
    exact ⟨T', .call' h₁ (.ret _), h₂⟩
  | pre _ ih =>
    obtain ⟨T', h₁, h₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), .pre h₂⟩
  | post _ ih =>
    obtain ⟨T', h₁, h₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), .post h₂⟩
  | keep _ ih =>
    obtain ⟨T', h₁, h₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), .pre (.post (.keep h₂))⟩
  | case _ _ ih₀ ih₁ =>
    obtain ⟨T₀', h₀, g₀⟩ := ih₀
    obtain ⟨T₁', h₁, g₁⟩ := ih₁
    exact ⟨_, .call' h₀ (.call' h₁ (.ret _)), .pre (.post (.case g₀ g₁))⟩

/-- **Splitting lemma**: a good plan of `A ◁ B` splits into good stages. -/
theorem split_good {A B : Ty} : ∀ {n e : Nat} {T : Plan (.seq A B) n e}, GoodP T →
    ∃ LR : Plan A n (mid A n) × Plan B (mid A n) e,
      Runs (Cmd.split T).rule LR ∧ GoodP LR.1 ∧ GoodP LR.2 := by
  intro n e T hT
  induction hT with
  | @ret n e v hv =>
    cases v with
    | seqv L R =>
      exact ⟨_, .ret _, PAll.cast rfl (mid_eq L R) hv.1, PAll.cast (mid_eq L R) rfl hv.2⟩
  | pre _ ih =>
    obtain ⟨LR, h₁, g₁, g₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), .pre g₁, g₂⟩
  | post _ ih =>
    obtain ⟨LR, h₁, g₁, g₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), g₁, .post g₂⟩
  | keep _ ih =>
    obtain ⟨LR, h₁, g₁, g₂⟩ := ih
    exact ⟨_, .call' h₁ (.ret _), .keep g₁, .keep g₂⟩
  | case _ _ ih₀ ih₁ =>
    obtain ⟨LR₀, h₀, g₀, g₀'⟩ := ih₀
    obtain ⟨LR₁, h₁, g₁, g₁'⟩ := ih₁
    exact ⟨_, .call' h₀ (.call' h₁ (.ret _)), .case g₀ g₁, .case g₀' g₁'⟩

/-! ## The boundary lemma: quotes are good, good values are readable -/

/-- Values of `A` are readable. -/
def Readable (A : Ty) : Prop :=
  ∀ {n e : Nat} (v : Val A n e), GoodV A v → ∃ D, Runs (Cmd.read (.ret v)).rule D

/-- Readable leaves make good plans readable. -/
theorem read_plan {A : Ty} (hA : Readable A) :
    ∀ {n e : Nat} {T : Plan A n e}, GoodP T → ∃ D, Runs (Cmd.read T).rule D := by
  intro n e T hT
  induction hT with
  | ret hv => exact hA _ hv
  | pre _ ih =>
    obtain ⟨D, h⟩ := ih
    exact ⟨_, .call' h (.ret _)⟩
  | post _ ih =>
    obtain ⟨D, h⟩ := ih
    exact ⟨_, .call' h (.ret _)⟩
  | keep _ ih =>
    obtain ⟨D, h⟩ := ih
    exact ⟨_, .call' h (.ret _)⟩
  | case _ _ ih₀ ih₁ =>
    obtain ⟨D₀, h₀⟩ := ih₀
    obtain ⟨D₁, h₁⟩ := ih₁
    exact ⟨_, .call' h₀ (.call' h₁ (.ret _))⟩

/-- Reading a function value: apply it to the quote and read the result. -/
theorem read_arrow {A B : Ty} (hqA : GoodV A (Val.quote A)) (hB : Readable B) {n e : Nat}
    (f : Val (.arr A B) n e) (hf : GoodV (.arr A B) f) :
    ∃ D, Runs (Cmd.read (.ret f)).rule D := by
  obtain ⟨P, hP, gP⟩ := hf (Val.quote A) hqA
  obtain ⟨D, hD⟩ := read_plan hB gP
  cases f <;> exact ⟨_, .call' hP (.call' hD (.ret _))⟩

/-- **Boundary lemma** (by induction on the type): `quote_A` is good and good values of `A`
are readable. -/
theorem quote_read : (A : Ty) → GoodV A (Val.quote A) ∧ Readable A
  | .one => ⟨trivial, fun v _ => by cases v; exact ⟨_, .ret _⟩⟩
  | .bit => ⟨trivial, fun v _ => by cases v; exact ⟨_, .ret _⟩⟩
  | .qreg _ => ⟨trivial, fun v _ => by cases v; exact ⟨_, .ret _⟩⟩
  | .tensor A B => by
    obtain ⟨qA, rA⟩ := quote_read A
    obtain ⟨qB, rB⟩ := quote_read B
    refine ⟨⟨qA, qB⟩, fun v hv => ?_⟩
    cases v with
    | pair v₁ v₂ hn he =>
      obtain ⟨D₁, h₁⟩ := rA v₁ hv.1
      obtain ⟨D₂, h₂⟩ := rB v₂ hv.2
      exact ⟨_, .call' h₁ (.call' h₂ (.ret _))⟩
  | .seq A B => by
    obtain ⟨qA, rA⟩ := quote_read A
    obtain ⟨qB, rB⟩ := quote_read B
    refine ⟨⟨.post (.keep (.ret qA)), .post (.keep (.ret qB))⟩, fun v hv => ?_⟩
    cases v with
    | seqv L R =>
      obtain ⟨D₁, h₁⟩ := read_plan rA hv.1
      obtain ⟨D₂, h₂⟩ := read_plan rB hv.2
      exact ⟨_, .call' h₁ (.call' h₂ (.ret _))⟩
  | .arr A B => by
    obtain ⟨qA, rA⟩ := quote_read A
    obtain ⟨qB, rB⟩ := quote_read B
    refine ⟨fun u hu => ?_, fun v hv => read_arrow qA rB v hv⟩
    obtain ⟨D, hD⟩ := rA u hu
    exact ⟨_, .call' hD (.ret _), .pre (.post (.keep (.ret qB)))⟩

theorem quote_good (A : Ty) : GoodV A (Val.quote A) := (quote_read A).1
theorem readable (A : Ty) : Readable A := (quote_read A).2

theorem env_quote_good : (Γ : Ctx) → EnvGood (Env.quote Γ)
  | [] => .nil
  | A :: Γ => .cons (quote_good A) (env_quote_good Γ)

/-! ## Good code -/

theorem prim_good (g : Gate) : GoodV (.arr g.ty g.ty) (Val.prim g) := by
  intro d r u hu
  obtain ⟨D, hD⟩ := readable g.ty u hu
  exact ⟨_, .call' hD (.ret _), .pre (.keep (.ret (quote_good _)))⟩

theorem castv_good (a b : Ty) (h : a.norm = b.norm) (ha : a.qfo = true) (hb : b.qfo = true) :
    GoodV (.arr a b) (Val.castv a b h ha hb) := by
  intro d r u hu
  obtain ⟨D, hD⟩ := readable a u hu
  exact ⟨_, .call' hD (.ret _), .pre (.keep (.ret (quote_good _)))⟩

theorem exposed_good {X A F : Ty} {n e' e : Nat} (hF : F.fo = true)
    (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (hf : GoodV (.arr X (.seq A F)) f) :
    GoodV (.arr X A) (Val.exposed hF f he) := by
  intro d r u hu
  obtain ⟨P, hP, gP⟩ := hf u hu
  obtain ⟨LR, hLR, g₁, g₂⟩ := split_good gP
  obtain ⟨D, hD⟩ := read_plan (readable F) g₂
  exact ⟨_, .call' hP (.call' hLR (.call' hD (.ret _))),
    .post (PAll.cast _ _ g₁)⟩

/-! ## Good environments split and exchange -/

theorem EnvGood.split : {Γ Γ₁ Γ₂ : Ctx} → {n e : Nat} → (s : Split Γ Γ₁ Γ₂) → {ρ : Env Γ n e} →
    EnvGood ρ → EnvGood (Env.split s ρ).ρ₁ ∧ EnvGood (Env.split s ρ).ρ₂
  | _, _, _, _, _, .nil, _, .nil => ⟨.nil, .nil⟩
  | _, _, _, _, _, .left s, _, .cons hv hρ =>
    have h := EnvGood.split s hρ
    ⟨.cons hv h.1, h.2⟩
  | _, _, _, _, _, .right s, _, .cons hv hρ =>
    have h := EnvGood.split s hρ
    ⟨h.1, .cons hv h.2⟩

theorem EnvGood.exch : {Γ Δ : Ctx} → {n e : Nat} → (E : Exchange Γ Δ) → {ρ : Env Δ n e} →
    EnvGood ρ → EnvGood (Env.exch E ρ).ρ
  | _, _, _, _, .refl, _, h => h
  | _, _, _, _, .swap, _, .cons hb (.cons ha hρ) => .cons ha (.cons hb hρ)
  | _, _, _, _, .keep E, _, .cons hv hρ => .cons hv (EnvGood.exch E hρ)
  | _, _, _, _, .comp E₁ E₂, _, h => EnvGood.exch E₁ (EnvGood.exch E₂ h)

/-! ## Good clients -/

theorem appArg_good {A B : Ty} {d f : Nat} {g : Val (.arr A B) d f} (hg : GoodV (.arr A B) g) :
    ClientGood (Client.appArg g) := by
  intro n e v hv
  obtain ⟨T, hT, gT⟩ := hg v hv
  exact ⟨T, .call' hT (.ret _), gT⟩

theorem pairR_good {A B : Ty} {d f : Nat} {v₁ : Val A d f} (h₁ : GoodV A v₁) :
    ClientGood (Client.pairR (B := B) v₁) := by
  intro n e v hv
  exact ⟨_, .ret _, .pre (.post (PAll.cast _ _ (.ret ⟨h₁, hv⟩)))⟩

theorem appFun_good {A B : Ty} {d f : Nat} {Tx : Plan A d f} (hx : GoodP Tx) :
    ClientGood (Client.appFun (B := B) Tx) := by
  intro n e v hv
  obtain ⟨T, hT, gT⟩ := bind_good (appArg_good hv) hx
  exact ⟨_, .call' hT (.ret _), .pre (.post (PAll.cast _ _ gT))⟩

theorem pairL_good {A B : Ty} {d f : Nat} {U : Plan B d f} (hU : GoodP U) :
    ClientGood (Client.pairL (A := A) U) := by
  intro n e v hv
  obtain ⟨T, hT, gT⟩ := bind_good (pairR_good hv) hU
  exact ⟨_, .call' hT (.ret _), .pre (.post (PAll.cast _ _ gT))⟩

theorem letSeq_good {A B C D : Ty} {d₁ f₁ d₂ f₂ : Nat} {κ : Client A C d₁ f₁}
    {η : Client B D d₂ f₂} (hκ : ClientGood κ) (hη : ClientGood η) :
    ClientGood (Client.letSeq κ η) := by
  intro n e v hv
  cases v with
  | seqv L R =>
    obtain ⟨TL, hL, gL⟩ := bind_good hκ hv.1
    obtain ⟨TR, hR, gR⟩ := bind_good hη hv.2
    exact ⟨_, .call' hL (.call' hR (.ret _)),
      .ret ⟨.post (.keep gL), .post (.keep gR)⟩⟩

theorem await_good {A B : Ty} (hA : A.fo = true) : ClientGood (Client.await (B := B) hA) := by
  intro n e v hv
  cases v with
  | seqv L R =>
    obtain ⟨D, hD⟩ := read_plan (readable A) hv.1
    obtain ⟨T, hT, gT⟩ := bind_good (pairR_good (quote_good A)) hv.2
    exact ⟨_, .call' hD (.call' hT (.ret _)), .pre (PAll.cast _ _ gT)⟩

theorem expose_good {X A F : Ty} (hF : F.fo = true) : ClientGood (Client.expose (X := X) (A := A) hF) := by
  intro n e v hv
  exact ⟨_, .ret _, .ret ⟨.ret (exposed_good hF v rfl hv), .pre (.keep (.ret (quote_good F)))⟩⟩

theorem assocL_good {A B C : Ty} : ClientGood (Client.assocL (A := A) (B := B) (C := C)) := by
  intro n e v hv
  cases v with
  | seqv P T =>
    obtain ⟨LR, hLR, g₁, g₂⟩ := split_good hv.1
    exact ⟨_, .call' hLR (.ret _), .ret ⟨g₁, .ret ⟨g₂, hv.2⟩⟩⟩

theorem assocR_good {A B C : Ty} : ClientGood (Client.assocR (A := A) (B := B) (C := C)) := by
  intro n e v hv
  cases v with
  | seqv L P =>
    obtain ⟨LR, hLR, g₁, g₂⟩ := split_good hv.2
    exact ⟨_, .call' hLR (.ret _), .ret ⟨.ret ⟨hv.1, g₁⟩, g₂⟩⟩

theorem interch_good {A B C D : Ty} :
    ClientGood (Client.interch (A := A) (B := B) (C := C) (D := D)) := by
  intro n e v hv
  cases v with
  | pair v₁ v₂ hn he =>
    cases v₁ with
    | seqv L R =>
      cases v₂ with
      | seqv M N =>
        obtain ⟨LM, h₁, g₁⟩ := bind_good (pairL_good hv.2.1) hv.1.1
        obtain ⟨RN, h₂, g₂⟩ := bind_good (pairL_good hv.2.2) hv.1.2
        exact ⟨_, .call' h₁ (.call' h₂ (.ret _)),
          .ret ⟨PAll.cast _ _ g₁, PAll.cast _ _ g₂⟩⟩

theorem mux_good {A : Ty} {d f : Nat} {T₀ T₁ : Plan A d f} (h₀ : GoodP T₀) (h₁ : GoodP T₁) :
    ClientGood (Client.mux T₀ T₁) := by
  intro n e v hv
  cases v with
  | wire _ =>
    exact ⟨_, .ret _, .pre (.ret ⟨.case h₀ h₁, .pre (.keep (.ret (quote_good Q)))⟩)⟩

/-! ## The fundamental lemma -/

/-- **Fundamental lemma**: an injection-free term evaluates under a good environment to a good
plan. -/
theorem fundamental {Γ : Ctx} {A : Ty} (t : Term .q Γ A) (h : t.injFree = true) {n e : Nat}
    (ρ : Env Γ n e) (hρ : EnvGood ρ) :
    ∃ T : Plan A n e, Runs (Cmd.eval t h ρ).rule T ∧ GoodP T := by
  match t, h, ρ, hρ with
  | .var _ _, _, .cons v .nil hn he, .cons hv _ =>
    exact ⟨_, .ret _, PAll.cast _ _ (.ret hv)⟩
  | .unit, _, .nil, _ => exact ⟨_, .ret _, .ret trivial⟩
  | .exch E t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ (EnvGood.exch E hρ)
    exact ⟨_, .call' hT (.ret _), .pre (.post gT)⟩
  | .lam t, h, ρ, hρ =>
    refine ⟨_, .ret _, .ret fun u hu => ?_⟩
    obtain ⟨T, hT, gT⟩ := fundamental t h _ (.cons hu hρ)
    exact ⟨T, .call' hT (.ret _), gT⟩
  | .app s f a, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨Tf, hf, gf⟩ := fundamental f (Bool.and_left h) _ hs.1
    obtain ⟨Ta, ha, ga⟩ := fundamental a (Bool.and_right h) _ hs.2
    obtain ⟨T, hT, gT⟩ := bind_good (appFun_good ga) gf
    exact ⟨_, .call' hf (.call' ha (.call' hT (.ret _))),
      .pre (.post (PAll.cast _ _ gT))⟩
  | .pair s t u, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨Tt, ht, gt⟩ := fundamental t (Bool.and_left h) _ hs.1
    obtain ⟨Tu, hu, gu⟩ := fundamental u (Bool.and_right h) _ hs.2
    obtain ⟨T, hT, gT⟩ := bind_good (pairL_good gu) gt
    exact ⟨_, .call' ht (.call' hu (.call' hT (.ret _))),
      .pre (.post (PAll.cast _ _ gT))⟩
  | .letUnit s t u, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨Tt, ht, gt⟩ := fundamental t (Bool.and_left h) _ hs.1
    have hκ : ClientGood (Client.letUnit u (Bool.and_right h) (Env.split s ρ).ρ₂) := by
      intro n' e' v _
      cases v with
      | unit =>
        obtain ⟨T, hT, gT⟩ := fundamental u (Bool.and_right h) _ hs.2
        exact ⟨_, .call' hT (.ret _), PAll.cast _ _ gT⟩
    obtain ⟨T, hT, gT⟩ := bind_good hκ gt
    exact ⟨_, .call' ht (.call' hT (.ret _)), .pre (.post (PAll.cast _ _ gT))⟩
  | .letPair s M N, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨TM, hM, gM⟩ := fundamental M (Bool.and_left h) _ hs.1
    have hκ : ClientGood (Client.letPair N (Bool.and_right h) (Env.split s ρ).ρ₂) := by
      intro n' e' v hv
      cases v with
      | pair v₁ v₂ hn he =>
        obtain ⟨T, hT, gT⟩ := fundamental N (Bool.and_right h) _ (.cons hv.1 (.cons hv.2 hs.2))
        exact ⟨_, .call' hT (.ret _), gT⟩
    obtain ⟨T, hT, gT⟩ := bind_good hκ gM
    exact ⟨_, .call' hM (.call' hT (.ret _)), .pre (.post (PAll.cast _ _ gT))⟩
  | .gate g, _, .nil, _ => exact ⟨_, .ret _, .ret (prim_good g)⟩
  | .inj .., h, _, _ => exact absurd h (by simp [Term.injFree])
  | .cast a b hn ha hb, _, .nil, _ => exact ⟨_, .ret _, .ret (castv_good a b hn ha hb)⟩
  | .seq s t u, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨T, ht, gt⟩ := fundamental t (Bool.and_left h) _ hs.1
    obtain ⟨U, hu, gu⟩ := fundamental u (Bool.and_right h) _ hs.2
    exact ⟨_, .call' ht (.call' hu (.ret _)),
      .pre (.post (PAll.cast _ _ (.ret ⟨.post (.keep gt), .post (.keep gu)⟩)))⟩
  | .letSeq s s' M N₁ N₂, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    have hs' := EnvGood.split s' hs.2
    obtain ⟨TM, hM, gM⟩ := fundamental M (Bool.and_left (Bool.and_left h)) _ hs.1
    have hl₁ : GoodV _ (Val.lam N₁ (Bool.and_right (Bool.and_left h))
        (Env.split s' (Env.split s ρ).ρ₂).ρ₁) := by
      intro d r u hu
      obtain ⟨T, hT, gT⟩ := fundamental N₁ (Bool.and_right (Bool.and_left h)) _ (.cons hu hs'.1)
      exact ⟨T, .call' hT (.ret _), gT⟩
    have hl₂ : GoodV _ (Val.lam N₂ (Bool.and_right h) (Env.split s' (Env.split s ρ).ρ₂).ρ₂) := by
      intro d r u hu
      obtain ⟨T, hT, gT⟩ := fundamental N₂ (Bool.and_right h) _ (.cons hu hs'.2)
      exact ⟨T, .call' hT (.ret _), gT⟩
    obtain ⟨T, hT, gT⟩ := bind_good (letSeq_good (appArg_good hl₁) (appArg_good hl₂)) gM
    exact ⟨_, .call' hM (.call' hT (.ret _)),
      .pre (.post (PAll.cast _ _ (.pre (.post (PAll.cast _ _ gT)))))⟩
  | .awaitQ hA t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ hρ
    obtain ⟨T', hT', gT'⟩ := bind_good (await_good hA) gT
    exact ⟨_, .call' hT (.call' hT' (.ret _)), gT'⟩
  | .expose hF t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ hρ
    obtain ⟨T', hT', gT'⟩ := bind_good (expose_good hF) gT
    exact ⟨_, .call' hT (.call' hT' (.ret _)), gT'⟩
  | .assocL t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ hρ
    obtain ⟨T', hT', gT'⟩ := bind_good assocL_good gT
    exact ⟨_, .call' hT (.call' hT' (.ret _)), gT'⟩
  | .assocR t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ hρ
    obtain ⟨T', hT', gT'⟩ := bind_good assocR_good gT
    exact ⟨_, .call' hT (.call' hT' (.ret _)), gT'⟩
  | .interch t, h, ρ, hρ =>
    obtain ⟨T, hT, gT⟩ := fundamental t h _ hρ
    obtain ⟨T', hT', gT'⟩ := bind_good interch_good gT
    exact ⟨_, .call' hT (.call' hT' (.ret _)), gT'⟩
  | .mux s c t₀ t₁, h, ρ, hρ =>
    have hs := EnvGood.split s hρ
    obtain ⟨Tc, hc, gc⟩ := fundamental c (Bool.and_left (Bool.and_left h)) _ hs.1
    obtain ⟨T₀, h₀, g₀⟩ := fundamental t₀ (Bool.and_right (Bool.and_left h)) _ hs.2
    obtain ⟨T₁, h₁, g₁⟩ := fundamental t₁ (Bool.and_right h) _ hs.2
    obtain ⟨T, hT, gT⟩ := bind_good (mux_good g₀ g₁) gc
    exact ⟨_, .call' hc (.call' h₀ (.call' h₁ (.call' hT (.ret _)))),
      .pre (.post (PAll.cast _ _ gT))⟩

/-- **Termination of normalisation**: the root command has a run for every pure derivation. -/
theorem normalize_runs {Γ : Ctx} {A : Ty} (t : Term .q Γ A) : ∃ D, Runs (normalize t) D := by
  obtain ⟨T, hT, gT⟩ := fundamental t.prep t.injFree_prep _ (env_quote_good (Γ ++ t.zctx))
  obtain ⟨D, hD⟩ := read_plan (readable A) gT
  exact ⟨D, .call' hT (.call' hD (.ret _))⟩

end Qif
