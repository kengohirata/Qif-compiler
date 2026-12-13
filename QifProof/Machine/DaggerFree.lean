import QifProof.Machine.Root

/-!
# Gate provenance: the compiler is dagger-free

`Circ` has no adjoint or inverse constructor, and the machine never inspects a gate.  This file
proves the stronger, semantic-free statement that the compiler never *synthesises* a gate:
every gate node of a compiled instruction list carries a gate symbol that already occurs in the
source derivation (`normalize_gates`, `compileQ_gates`, `pipeline_gates`).  In particular no
pass produces `s†`, `t†` or any other inverse of a source gate.

The proof is a second instance of the run-soundness meta-theorem (`Runs.sound_gen`, the
generic form of `Runs.sound`): every rule of the machine returns data whose gate symbols are
among those of its arguments (`Cmd.rule_gates`).
-/

namespace Qif

/-! ## Gate symbols of syntax and data -/

/-- The gate symbols of an instruction list (`id` and block swaps carry none). -/
def Circ.gates : {k : Nat} → Circ k → List Gate
  | _, .id _ => []
  | _, .gate g _ => [g]
  | _, .swap .. => []
  | _, .seq c₁ c₂ => c₁.gates ++ c₂.gates
  | _, .par c₁ c₂ _ => c₁.gates ++ c₂.gates
  | _, .ctrl c₀ c₁ _ => c₀.gates ++ c₁.gates

/-- The gate symbols of a derivation (its `gate g` leaves). -/
def Term.gates {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → List Gate
  | .gate g => [g]
  | .var .. | .unit | .inj .. | .cast .. | .meas | .bconst _ | .ket _ => []
  | .exch _ t | .lam t | .awaitQ _ t | .expose _ t | .assocL t | .assocR t | .interch t
  | .embed _ _ t | .glob _ t | .cwhile _ _ t => t.gates
  | .app _ t u | .pair _ t u | .letUnit _ t u | .letPair _ t u | .seq _ t u => t.gates ++ u.gates
  | .letSeq _ _ t u v | .mux _ t u v | .cif _ _ t u v => t.gates ++ u.gates ++ v.gates

mutual
/-- The gate symbols of a machine value (closures contribute their body and environment). -/
def Val.gates : Val A n e → List Gate
  | .unit | .bitw | .wire _ | .castv .. | .formal .. => []
  | .prim g => [g]
  | .pair v₁ v₂ _ _ => v₁.gates ++ v₂.gates
  | .seqv L R => L.gates ++ R.gates
  | .lam t _ ρ => t.gates ++ ρ.gates
  | .exposed _ f _ => f.gates
/-- The gate symbols of a plan. -/
def Plan.gates : Plan A n e → List Gate
  | .ret v => v.gates
  | .pre P T => P.gates ++ T.gates
  | .post T P => T.gates ++ P.gates
  | .keep _ T _ _ => T.gates
  | .case T₀ T₁ _ _ => T₀.gates ++ T₁.gates
/-- The gate symbols of an environment. -/
def Env.gates : Env Γ n e → List Gate
  | .nil => []
  | .cons v ρ _ _ => v.gates ++ ρ.gates
end

/-- The gate symbols of a client. -/
def Client.gates : Client A B d f → List Gate
  | .appArg g => g.gates
  | .appFun Tx => Tx.gates
  | .pairL U => U.gates
  | .pairR v => v.gates
  | .letUnit N _ ρ => N.gates ++ ρ.gates
  | .letPair N _ ρ => N.gates ++ ρ.gates
  | .letSeq K H => K.gates ++ H.gates
  | .await _ | .expose _ | .assocL | .assocR | .interch => []
  | .mux T₀ T₁ => T₀.gates ++ T₁.gates

/-- The gate symbols of the arguments of a command. -/
def Cmd.gates : Cmd → List Gate
  | .eval t _ ρ => t.gates ++ ρ.gates
  | .ap f v => f.gates ++ v.gates
  | .bind T K => T.gates ++ K.gates
  | .invoke K v => K.gates ++ v.gates
  | .split T => T.gates
  | .read T => T.gates

/-- The gate symbols of a reply. -/
def Cmd.replyGates : (c : Cmd) → c.Reply → List Gate
  | .eval (A := A) (n := n) (e := e) .., T => (T : Plan A n e).gates
  | .ap (B := B) (n := n) (e := e) (d := d) (r := r) .., T => (T : Plan B (d + n) (r + e)).gates
  | .bind (B := B) (n := n) (e := e) (d := d) (f := f) .., T => (T : Plan B (n + d) (e + f)).gates
  | .invoke (B := B) (n := n) (e := e) (d := d) (f := f) .., T =>
    (T : Plan B (n + d) (e + f)).gates
  | .split (A := A) (B := B) (n := n) (e := e) .., LR =>
    (LR : Plan A n (mid A n) × Plan B (mid A n) e).1.gates ++ LR.2.gates
  | .read (A := A) (n := n) .., D => (D : Circ (n + A.neg)).gates

/-- **The provenance specification** of a command: every gate symbol of the reply is a gate
symbol of the arguments. -/
def Cmd.GSpec (c : Cmd) (r : c.Reply) : Prop := ∀ g, g ∈ c.replyGates r → g ∈ c.gates

/-! ## Generic run soundness -/

/-- Weakest precondition of a rule body for an arbitrary specification of commands. -/
def Prog.WPg (S : (c : Cmd) → c.Reply → Prop) {α : Type} : Prog α → (α → Prop) → Prop
  | .ret a, Q => Q a
  | .call c k, Q => ∀ r, S c r → (k r).WPg S Q

/-- **Run soundness for an arbitrary specification**: if every rule establishes the
specification of its command, so does every terminating run. -/
theorem Runs.sound_gen (S : (c : Cmd) → c.Reply → Prop) (hrule : ∀ c : Cmd, c.rule.WPg S (S c)) :
    ∀ {α : Type} {p : Prog α} {a : α}, Runs p a → ∀ Q, p.WPg S Q → Q a := by
  intro α p a hr
  induction hr with
  | ret a => intro Q h; exact h
  | call c k r a _ _ ih₁ ih₂ =>
    intro Q h
    exact ih₂ Q (h r (ih₁ _ (hrule c)))

namespace DaggerFree

/-! ## Syntax -/

@[simp] theorem gates_castCtx {m : Mode} {Γ Γ' : Ctx} {a : Ty} (h : Γ = Γ') (t : Term m Γ a) :
    (t.castCtx h).gates = t.gates := by
  subst h; rfl

theorem gates_injTup (k : Nat) : (r : Nat) → (injTup k r).gates = []
  | 0 => rfl
  | r + 1 => by simp [injTup, Term.gates, gates_injTup k r]

theorem gates_injClosure (k K : Nat) (h : k ≤ K) : (injClosure k K h).gates = [] := by
  simp [injClosure, Term.app', Term.gates, gates_injTup]

/-- The preparation pass neither adds nor removes gates. -/
theorem gates_prep {m : Mode} {Γ : Ctx} {A : Ty} (t : Term m Γ A) : t.prep.gates = t.gates := by
  induction t with
  | inj k K h => exact gates_injClosure k K h
  | var _ _ => rfl
  | unit => rfl
  | gate _ => rfl
  | cast _ _ _ _ _ => rfl
  | exch _ t ih => simp only [Term.prep, Term.gates]; exact ih
  | lam t ih => simp only [Term.prep, Term.gates]; exact ih
  | awaitQ _ t ih => simp only [Term.prep, Term.gates]; exact ih
  | expose _ t ih => simp only [Term.prep, Term.gates]; exact ih
  | assocL t ih => simp only [Term.prep, Term.gates]; exact ih
  | assocR t ih => simp only [Term.prep, Term.gates]; exact ih
  | interch t ih => simp only [Term.prep, Term.gates]; exact ih
  | app _ t u iht ihu => simp [Term.prep, Term.gates, iht, ihu]
  | pair _ t u iht ihu => simp [Term.prep, Term.gates, iht, ihu]
  | letUnit _ t u iht ihu => simp [Term.prep, Term.gates, iht, ihu]
  | letPair _ t u iht ihu => simp [Term.prep, Term.gates, iht, ihu]
  | seq _ t u iht ihu => simp [Term.prep, Term.gates, iht, ihu]
  | letSeq _ _ t u v iht ihu ihv => simp [Term.prep, Term.gates, iht, ihu, ihv]
  | mux _ c t e ihc iht ihe => simp [Term.prep, Term.gates, ihc, iht, ihe]
  | embed _ _ _ _ => exact gates_castCtx _ _
  | meas => rfl
  | bconst _ => rfl
  | ket _ => rfl
  | cif _ _ _ _ _ _ _ _ => exact gates_castCtx _ _
  | glob _ _ _ => rfl
  | cwhile _ _ _ _ => rfl

/-! ## Data -/

@[simp] theorem gates_circ_cast {k k' : Nat} (h : k = k') (c : Circ k) :
    (c.cast h).gates = c.gates := by
  subst h; rfl

@[simp] theorem gates_plan_cast {A : Ty} {n e n' e' : Nat} (h₁ : n = n') (h₂ : e = e')
    (T : Plan A n e) : (T.cast h₁ h₂).gates = T.gates := by
  subst h₁; subst h₂; rfl

@[simp] theorem gates_seqIntro {A B : Ty} {n₁ e₁ n₂ e₂ : Nat} (T : Plan A n₁ e₁)
    (U : Plan B n₂ e₂) : (seqIntro T U).gates = T.gates ++ U.gates := by
  simp [seqIntro, Val.gates, Plan.gates, Circ.gates]

@[simp] theorem gates_quote : (A : Ty) → (Val.quote A).gates = []
  | .one | .bit | .qreg _ | .arr _ _ => rfl
  | .tensor A B => by simp [Val.quote, Val.gates, gates_quote A, gates_quote B]
  | .seq A B => (gates_seqIntro _ _).trans (by simp [Plan.gates, gates_quote A, gates_quote B])

@[simp] theorem gates_env_quote : (Γ : Ctx) → (Env.quote Γ).gates = []
  | [] => rfl
  | A :: Γ => by simp [Env.quote, Env.gates, gates_env_quote Γ]

/-- Splitting an environment distributes its gates and adds none. -/
theorem gates_split : {Γ Γ₁ Γ₂ : Ctx} → {n e : Nat} → (s : Split Γ Γ₁ Γ₂) → (ρ : Env Γ n e) →
    (∀ g, g ∈ (Env.split s ρ).ρ₁.gates → g ∈ ρ.gates) ∧
    (∀ g, g ∈ (Env.split s ρ).ρ₂.gates → g ∈ ρ.gates) ∧
    (Env.split s ρ).πi.gates = [] ∧ (Env.split s ρ).πo.gates = []
  | _, _, _, _, _, .nil, .nil => ⟨fun _ h => h, fun _ h => h, rfl, rfl⟩
  | _, _, _, _, _, .left s, .cons v ρ hn he => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := gates_split s ρ
    rw [Env.split]; dsimp only
    simp only [Env.gates, Circ.gates, List.mem_append, List.nil_append, h₃, h₄, and_self,
      and_true]
    exact ⟨fun g h => h.elim Or.inl (fun h => Or.inr (h₁ g h)), fun g h => Or.inr (h₂ g h)⟩
  | _, _, _, _, _, .right s, .cons v ρ hn he => by
    obtain ⟨h₁, h₂, h₃, h₄⟩ := gates_split s ρ
    rw [Env.split]; dsimp only
    simp only [Env.gates, Circ.gates, List.mem_append, List.append_nil, h₃, h₄, and_self,
      and_true]
    exact ⟨fun g h => Or.inr (h₁ g h), fun g h => h.elim Or.inl (fun h => Or.inr (h₂ g h))⟩

/-- Exchanging an environment keeps its gates and adds none. -/
theorem gates_exch : {Γ Δ : Ctx} → {n e : Nat} → (E : Exchange Γ Δ) → (ρ : Env Δ n e) →
    (∀ g, g ∈ (Env.exch E ρ).ρ.gates → g ∈ ρ.gates) ∧
    (Env.exch E ρ).πi.gates = [] ∧ (Env.exch E ρ).πo.gates = []
  | _, _, _, _, .refl, ρ => ⟨fun _ h => h, rfl, rfl⟩
  | _, _, _, _, .swap, .cons vb (.cons va ρ hn₁ he₁) hn he => by
    rw [Env.exch]; dsimp only
    simp only [Env.gates, Circ.gates, List.mem_append, List.append_nil, and_true]
    intro g h; rcases h with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | _, _, _, _, .keep E, .cons v ρ hn he => by
    obtain ⟨h₁, h₂, h₃⟩ := gates_exch E ρ
    rw [Env.exch]; dsimp only
    simp only [Env.gates, Circ.gates, List.mem_append, List.nil_append, h₂, h₃, and_true]
    exact fun g h => h.elim Or.inl (fun h => Or.inr (h₁ g h))
  | _, _, _, _, .comp E₁ E₂, ρ => by
    obtain ⟨h₁, h₂, h₃⟩ := gates_exch E₂ ρ
    obtain ⟨h₁', h₂', h₃'⟩ := gates_exch E₁ (Env.exch E₂ ρ).ρ
    rw [Env.exch]; dsimp only
    simp only [Circ.gates, h₂, h₃, h₂', h₃', List.append_nil, and_true]
    exact fun g h => h₁ g (h₁' g h)

/-! ## Assembly helpers add no gates (beyond the named gate of `gateApply`) -/

@[simp] theorem gates_wrap {Γ Γ₁ Γ₂ : Ctx} {n e : Nat} {B : Ty} (s : Split Γ Γ₁ Γ₂)
    (ρ : Env Γ n e)
    (T : Plan B ((Env.split s ρ).n₁ + (Env.split s ρ).n₂) ((Env.split s ρ).e₁ + (Env.split s ρ).e₂)) :
    ((Env.split s ρ).wrap T).gates = T.gates := by
  obtain ⟨-, -, h₃, h₄⟩ := gates_split s ρ
  simp [SplitR.wrap, Plan.gates, h₃, h₄]

@[simp] theorem gates_swapIO {B : Ty} {n d e f : Nat} (T : Plan B (d + n) (f + e)) :
    T.swapIO.gates = T.gates := by
  simp [Plan.swapIO, Plan.gates, Circ.gates]

@[simp] theorem gates_keepBind {B : Ty} {n' e' n e d f : Nat} (k : Nat)
    (T : Plan B (n' + d) (e' + f)) (hn : n' + k = n) (he : e' + k = e) :
    (keepBind k T hn he).gates = T.gates := by
  simp [keepBind, Plan.gates, Circ.gates]

@[simp] theorem gates_caseBind {B : Ty} {n' e' n e d f : Nat} (T₀ T₁ : Plan B (n' + d) (e' + f))
    (hn : n' + 1 = n) (he : e' + 1 = e) : (caseBind T₀ T₁ hn he).gates = T₀.gates ++ T₁.gates := by
  simp [caseBind, Plan.gates, Circ.gates]

/-- The only rule that places a gate node: the named gate of a `prim` value. -/
@[simp] theorem gates_gateApply (g : Gate) {d r : Nat} (v : Val g.ty d r)
    (D : Circ (d + g.ty.neg)) : (gateApply g v D).gates = D.gates ++ [g] := by
  simp [gateApply, Plan.gates, Circ.gates]

@[simp] theorem gates_castApply {a b : Ty} (h : a.norm = b.norm) (ha : a.qfo = true)
    (hb : b.qfo = true) {d r : Nat} (v : Val a d r) (D : Circ (d + a.neg)) :
    (castApply h ha hb v D).gates = D.gates := by
  simp [castApply, Plan.gates]

@[simp] theorem gates_formalApply (A B : Ty) {d r : Nat} (v : Val A d r) (D : Circ (d + A.neg)) :
    (formalApply A B v D).gates = D.gates := by
  simp [formalApply, Plan.gates, Circ.gates]

@[simp] theorem gates_exposeApply {X A F : Ty} {n e' e d r : Nat} (hF : F.fo = true)
    (f : Val (.arr X (.seq A F)) n e') (he : e' + F.pos = e) (v : Val X d r)
    (L : Plan A (d + n) (mid A (d + n))) (D : Circ (mid A (d + n) + F.neg)) :
    (exposeApply hF f he v L D).gates = L.gates ++ D.gates := by
  simp [exposeApply, Plan.gates, Circ.gates]

@[simp] theorem gates_pairRead {A B : Ty} {n₁ e₁ n₂ e₂ n : Nat} (v₁ : Val A n₁ e₁)
    (v₂ : Val B n₂ e₂) (hn : n₁ + n₂ = n) (D₁ : Circ (n₁ + A.neg)) (D₂ : Circ (n₂ + B.neg)) :
    (pairRead v₁ v₂ hn D₁ D₂).gates = D₁.gates ++ D₂.gates := by
  simp [pairRead, Circ.gates]

@[simp] theorem gates_seqRead {A B : Ty} {n m : Nat} (L : Plan A n m) (DL : Circ (n + A.neg))
    (DR : Circ (m + B.neg)) : (seqRead (B := B) L DL DR).gates = DL.gates ++ DR.gates := by
  simp [seqRead, Circ.gates]

@[simp] theorem gates_arrowRead {A B : Ty} {n e : Nat} (f : Val (.arr A B) n e)
    (D : Circ (A.pos + n + B.neg)) : (arrowRead f D).gates = D.gates := by
  simp [arrowRead, Circ.gates]

@[simp] theorem gates_letSeqVal {C D : Ty} {n m e d₁ f₁ d₂ f₂ : Nat}
    (TL : Plan C (n + d₁) (m + f₁)) (TR : Plan D (m + d₂) (e + f₂)) :
    (letSeqVal TL TR).gates = TL.gates ++ TR.gates := by
  simp [letSeqVal, Val.gates, Plan.gates, Circ.gates]

@[simp] theorem gates_awaitPlan {A B : Ty} {n m e : Nat} (hA : A.fo = true) (L : Plan A n m)
    (D : Circ (n + A.neg)) (T : Plan (.tensor A B) (m + A.pos) (e + A.neg)) :
    (awaitPlan hA L D T).gates = D.gates ++ T.gates := by
  simp [awaitPlan, Plan.gates, Circ.gates]

@[simp] theorem gates_exposeVal {X A F : Ty} {n e : Nat} (hF : F.fo = true)
    (f : Val (.arr X (.seq A F)) n e) : (exposeVal hF f).gates = f.gates := by
  simp [exposeVal, Val.gates, Plan.gates, Circ.gates]

@[simp] theorem gates_muxPlan {A : Ty} {d f : Nat} (T₀ T₁ : Plan A d f) :
    (muxPlan T₀ T₁).gates = T₀.gates ++ T₁.gates := by
  simp [muxPlan, Val.gates, Plan.gates, Circ.gates]

/-- Unfold provenance hypotheses into membership statements and close the goal. -/
macro "gsolve" : tactic => `(tactic| (
  (try simp only [Cmd.GSpec, Cmd.replyGates, Cmd.gates, Plan.gates, Val.gates, Env.gates,
    Client.gates, Term.gates, Circ.gates, gates_plan_cast, gates_circ_cast, gates_quote,
    gates_env_quote, gates_seqIntro, gates_swapIO, gates_keepBind, gates_caseBind,
    gates_gateApply, gates_castApply, gates_formalApply, gates_exposeApply, gates_pairRead,
    gates_seqRead, gates_arrowRead, gates_letSeqVal, gates_awaitPlan, gates_exposeVal,
    gates_muxPlan, gates_wrap, List.mem_append, List.append_nil, List.nil_append,
    List.mem_singleton, List.not_mem_nil, or_false, false_or] at *) <;>
  grind))

/-! ## Every rule returns only gates of its arguments -/

theorem evalRule_gates {Γ : Ctx} {A : Ty} {n e : Nat} (t : Term .q Γ A) (h : t.injFree = true)
    (ρ : Env Γ n e) : (evalRule t h ρ).WPg Cmd.GSpec (Cmd.GSpec (.eval t h ρ)) := by
  match t, h, ρ with
  | .var _ _, _, .cons v .nil hn he => intro g hg; gsolve
  | .unit, _, .nil => intro g hg; gsolve
  | .exch E t, h, ρ =>
    intro (T : Plan _ _ _) hT g hg
    have := gates_exch E ρ
    gsolve
  | .lam t, h, ρ => intro g hg; gsolve
  | .app s f a, h, ρ =>
    intro (Tf : Plan _ _ _) hTf (Ta : Plan _ _ _) hTa (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    gsolve
  | .pair s t u, h, ρ =>
    intro (Tt : Plan _ _ _) hTt (Tu : Plan _ _ _) hTu (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    gsolve
  | .letUnit s t u, h, ρ =>
    intro (Tt : Plan _ _ _) hTt (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    gsolve
  | .letPair s M N, h, ρ =>
    intro (TM : Plan _ _ _) hTM (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    gsolve
  | .gate g, _, .nil => intro g' hg'; gsolve
  | .inj .., h, _ => exact absurd h (by simp [Term.injFree])
  | .cast a b hn ha hb, _, .nil => intro g hg; gsolve
  | .seq s t u, h, ρ =>
    intro (T : Plan _ _ _) hT (U : Plan _ _ _) hU g hg
    have := gates_split s ρ
    gsolve
  | .letSeq s s' M N₁ N₂, h, ρ =>
    intro (TM : Plan _ _ _) hTM (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    have := gates_split s' (Env.split s ρ).ρ₂
    gsolve
  | .awaitQ hA t, h, ρ => intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT' g hg; gsolve
  | .expose hF t, h, ρ => intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT' g hg; gsolve
  | .assocL t, h, ρ => intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT' g hg; gsolve
  | .assocR t, h, ρ => intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT' g hg; gsolve
  | .interch t, h, ρ => intro (T : Plan _ _ _) hT (T' : Plan _ _ _) hT' g hg; gsolve
  | .mux s c t₀ t₁, h, ρ =>
    intro (Tc : Plan _ _ _) hTc (T₀ : Plan _ _ _) hT₀ (T₁ : Plan _ _ _) hT₁ (T : Plan _ _ _) hT g hg
    have := gates_split s ρ
    gsolve

theorem apRule_gates {A B : Ty} {n e d r : Nat} (f : Val (.arr A B) n e) (v : Val A d r) :
    (apRule f v).WPg Cmd.GSpec (Cmd.GSpec (.ap f v)) := by
  match f, v with
  | .lam t h ρ, v => intro (T : Plan _ _ _) hT g hg; gsolve
  | .prim g, v => intro (D : Circ _) hD g' hg'; gsolve
  | .castv _ _ hn ha hb, v => intro (D : Circ _) hD g hg; gsolve
  | .exposed hF f he, v => intro (P : Plan _ _ _) hP LR hLR (D : Circ _) hD g hg; gsolve
  | .formal A B, v => intro (D : Circ _) hD g hg; gsolve

theorem bindRule_gates {A B : Ty} {n e d f : Nat} (T : Plan A n e) (K : Client A B d f) :
    (bindRule T K).WPg Cmd.GSpec (Cmd.GSpec (.bind T K)) := by
  match T with
  | .ret v => intro (T' : Plan _ _ _) hT' g hg; gsolve
  | .pre P T => intro (T' : Plan _ _ _) hT' g hg; gsolve
  | .post T P => intro (T' : Plan _ _ _) hT' g hg; gsolve
  | .keep k T hn he => intro (T' : Plan _ _ _) hT' g hg; gsolve
  | .case T₀ T₁ hn he => intro (T₀' : Plan _ _ _) h₀ (T₁' : Plan _ _ _) h₁ g hg; gsolve

theorem invokeRule_gates {A B : Ty} {n e d f : Nat} (K : Client A B d f) (v : Val A n e) :
    (invokeRule K v).WPg Cmd.GSpec (Cmd.GSpec (.invoke K v)) := by
  match K, v with
  | .appArg g, v => intro (T : Plan _ _ _) hT g' hg'; gsolve
  | .appFun Tx, v => intro (T : Plan _ _ _) hT g hg; gsolve
  | .pairL U, v => intro (T : Plan _ _ _) hT g hg; gsolve
  | .pairR v₁, v => intro g hg; gsolve
  | .letUnit N hN ρ, .unit => intro (T : Plan _ _ _) hT g hg; gsolve
  | .letPair N hN ρ, .pair v₁ v₂ hn he => intro (T : Plan _ _ _) hT g hg; gsolve
  | .letSeq K H, .seqv L R => intro (TL : Plan _ _ _) hTL (TR : Plan _ _ _) hTR g hg; gsolve
  | .await hA, .seqv L R => intro (D : Circ _) hD (T : Plan _ _ _) hT g hg; gsolve
  | .expose hF, v => intro g hg; gsolve
  | .assocL, .seqv P T => intro LR hLR g hg; gsolve
  | .assocR, .seqv L P => intro RT hRT g hg; gsolve
  | .interch, .pair (.seqv L R) (.seqv M N) hn he =>
    intro (LM : Plan _ _ _) hLM (RN : Plan _ _ _) hRN g hg; gsolve
  | .mux T₀ T₁, .wire _ => intro g hg; gsolve

theorem splitRule_gates {A B : Ty} {n e : Nat} (T : Plan (.seq A B) n e) :
    (splitRule T).WPg Cmd.GSpec (Cmd.GSpec (.split T)) := by
  match T with
  | .ret (.seqv L R) => intro g hg; gsolve
  | .pre P T => intro LR hLR g hg; gsolve
  | .post T P => intro LR hLR g hg; gsolve
  | .keep k T hn he => intro LR hLR g hg; gsolve
  | .case T₀ T₁ hn he => intro LR₀ h₀ LR₁ h₁ g hg; gsolve

theorem readRet_gates {A : Ty} {n e : Nat} (v : Val A n e) :
    (readRet v).WPg Cmd.GSpec (Cmd.GSpec (.read (.ret v))) := by
  match v with
  | .unit => intro g hg; gsolve
  | .bitw => intro g hg; gsolve
  | .wire _ => intro g hg; gsolve
  | .pair v₁ v₂ hn _ =>
    intro (D₁ : Circ _) h₁ (D₂ : Circ _) h₂ g hg; have hg' : g ∈ D₁.gates ++ D₂.gates := by rw [← gates_pairRead v₁ v₂ hn D₁ D₂]; exact hg
    clear hg; gsolve
  | .seqv L R =>
    intro (DL : Circ _) hL (DR : Circ _) hR g hg; have hg' : g ∈ DL.gates ++ DR.gates := by rw [← gates_seqRead L DL DR]; exact hg
    clear hg; gsolve
  | .lam t h ρ =>
    intro (P : Plan _ _ _) hP (D : Circ _) hD g hg; have hg' : g ∈ D.gates := by rw [← gates_arrowRead _ D]; exact hg
    clear hg; gsolve
  | .prim g =>
    intro (P : Plan _ _ _) hP (D : Circ _) hD g' hg'; have hg'' : g' ∈ D.gates := by rw [← gates_arrowRead (Val.prim g) D]; exact hg'
    clear hg'; gsolve
  | .castv a b hn ha hb =>
    intro (P : Plan _ _ _) hP (D : Circ _) hD g hg; have hg' : g ∈ D.gates := by rw [← gates_arrowRead _ D]; exact hg
    clear hg; gsolve
  | .exposed hF f he =>
    intro (P : Plan _ _ _) hP (D : Circ _) hD g hg; have hg' : g ∈ D.gates := by rw [← gates_arrowRead _ D]; exact hg
    clear hg; gsolve
  | .formal A B =>
    intro (P : Plan _ _ _) hP (D : Circ _) hD g hg; have hg' : g ∈ D.gates := by rw [← gates_arrowRead _ D]; exact hg
    clear hg; gsolve

theorem readRule_gates {A : Ty} {n e : Nat} (T : Plan A n e) :
    (readRule T).WPg Cmd.GSpec (Cmd.GSpec (.read T)) := by
  match T with
  | .ret v => exact readRet_gates v
  | .pre P T => intro (D : Circ _) hD g hg; gsolve
  | .post T P => intro (D : Circ _) hD g hg; gsolve
  | .keep k T hn _ => intro (D : Circ _) hD g hg; gsolve
  | .case T₀ T₁ hn _ => intro (D₀ : Circ _) h₀ (D₁ : Circ _) h₁ g hg; gsolve

end DaggerFree

open DaggerFree in
/-- **Every rule of the machine returns only gate symbols of its arguments.** -/
theorem Cmd.rule_gates : (c : Cmd) → c.rule.WPg Cmd.GSpec (Cmd.GSpec c)
  | .eval t h ρ => evalRule_gates t h ρ
  | .ap f v => apRule_gates f v
  | .bind T K => bindRule_gates T K
  | .invoke K v => invokeRule_gates K v
  | .split T => splitRule_gates T
  | .read T => readRule_gates T

/-! ## Gate provenance of the compiler -/

/-- **Gate provenance of the machine**: every gate node of the normal list of a derivation
carries a gate symbol of the derivation. -/
theorem normalize_gates {Γ : Ctx} {A : Ty} (t : Term .q Γ A) {D : Circ (normWidth t)}
    (h : Runs (normalize t) D) : ∀ g ∈ D.gates, g ∈ t.gates := by
  refine Runs.sound_gen Cmd.GSpec Cmd.rule_gates h (fun D => ∀ g ∈ Circ.gates D, g ∈ t.gates) ?_
  intro (T : Plan _ _ _) hT (D : Circ _) hD g hg
  have h₁ := hT g (hD g hg)
  simp only [Cmd.gates, DaggerFree.gates_env_quote, List.append_nil, DaggerFree.gates_prep] at h₁
  exact h₁

/-- **Gate provenance (dagger-freeness) of the compiler**: every gate node of a compiled list
carries a gate symbol of the source derivation; nothing is inverted or synthesised. -/
theorem compileQ_gates {fuel : Nat} {Γ : Ctx} {a : Ty} {t : Term .q Γ a} {c : Compiled Γ a}
    (h : compileQ fuel t = .ok c) : ∀ g ∈ c.list.gates, g ∈ t.gates := by
  obtain ⟨D, hD, rfl⟩ := compileQ_runs h
  intro g hg
  have e : (arrange t D).gates = D.gates := by simp [arrange, Circ.gates]
  exact normalize_gates t hD g (e ▸ hg)

/-- **Gate provenance of the C-mode pipeline**: every gate node of the compiled list is a gate
symbol of the compiled (dilated, possibly simplified) body. -/
theorem pipeline_gates {opts : Options} {Γ : Ctx} {a : Ty} {t : Term .c Γ a}
    {art : CompiledProgram Γ a} (h : pipeline opts t = .ok art) :
    ∀ g ∈ art.compiled.list.gates, g ∈ art.body.gates := by
  unfold pipeline at h
  dsimp only at h
  generalize (if opts.simplify then simplify opts.budget (dilate t).body else (dilate t).body) = b
    at h
  split at h
  · cases h
  · rename_i c hc
    cases h
    exact compileQ_gates hc

end Qif
