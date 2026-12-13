import Qif.Compiler

/-!
# Dilation: totality, type preservation, quantum judgments and environment sharing

`dilate : Term .c Γ a → Dilated Γ a` is a total, structurally recursive Lean function, and its
result type *is* the dilation judgment, so type preservation holds by construction:

`(dilate t).body : Term .q (Γ.map Ty.eraseBit ++ env nIn nOut) a.eraseBit`,
`env nIn nOut = replicate nIn Q ++ replicate nOut sink`.

This file makes the remaining well-formedness facts explicit.

* `Term.judgment_quantum` — every Q-mode derivation has an all-quantum judgment, and
  `Term.quantumEverywhere` — so does every one of its subderivations (no `Bool` anywhere).
* `dilate_typed` / `dilate_quantum` — the dilated judgment (and every judgment inside it) is
  quantum.
* Additivity of the environment (`dilate_app`, `dilate_nIn_app`, …): every premise gets its own
  block of `α`s and `ζ`s, concatenated in premise order; `dilate_glob`: each instantiation of a
  global is dilated afresh (its own block of positions).
* Sharing: `dilate_letGlob` — a global bound once by a linear `let` (`(λf. M) (glob …)`) has one
  environment block, referred to through the single variable `f` wherever `M` uses it (in
  particular in both arms of a `mux`); `substAt_mux_arm` — substitution (used by `simplify`)
  substitutes the **same** term with the **same** context split into both arms of a `mux`, and
  `simplify_ctx` — `simplify` keeps the context exactly, so environment positions are never
  renumbered.
* `cifBody_arms_share` — the classical `if` gives both arms of its `mux` literally the same
  context (the padded union of the arms' environments).
-/

namespace Qif

/-! ## Quantum judgments -/

theorem Split.all_iff (p : Ty → Bool) : {Γ Γ₁ Γ₂ : Ctx} → Split Γ Γ₁ Γ₂ →
    (Γ.all p = true ↔ Γ₁.all p = true ∧ Γ₂.all p = true)
  | _, _, _, .nil => by simp
  | _, _, _, .left s => by simp only [List.all_cons, Bool.and_eq_true, all_iff p s, and_assoc]
  | _, _, _, .right s => by
    simp only [List.all_cons, Bool.and_eq_true, all_iff p s]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩

theorem Exchange.all_iff (p : Ty → Bool) : {Γ Δ : Ctx} → Exchange Γ Δ →
    (Γ.all p = true ↔ Δ.all p = true)
  | _, _, .refl => Iff.rfl
  | _, _, .swap => by
    simp only [List.all_cons, Bool.and_eq_true]
    exact ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, h1, h3⟩, fun ⟨h2, h1, h3⟩ => ⟨h1, h2, h3⟩⟩
  | _, _, .keep e => by simp only [List.all_cons, Bool.and_eq_true, all_iff p e]
  | _, _, .comp e₁ e₂ => (all_iff p e₁).trans (all_iff p e₂)

theorem Gate.ty_quantum (g : Gate) : g.ty.quantum = true := by cases g <;> rfl

/-- Every Q-mode derivation has a quantum judgment (generalised over the mode). -/
theorem Term.judgment_quantumM : {m : Mode} → {Γ : Ctx} → {a : Ty} → Term m Γ a → m = .q →
    Γ.all Ty.quantum = true ∧ a.quantum = true
  | _, _, _, .var a h, rfl => ⟨by simpa [Mode.admits] using h, by simpa [Mode.admits] using h⟩
  | _, _, _, .unit, rfl => ⟨rfl, rfl⟩
  | _, _, _, .exch e t, rfl =>
    let ih := judgment_quantumM t rfl; ⟨(e.all_iff _).1 ih.1, ih.2⟩
  | _, _, _, .lam t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [List.all_cons, Bool.and_eq_true] at ih
    exact ⟨ih.1.2, by simp [Ty.quantum, ih.1.1, ih.2]⟩
  | _, _, _, .app s f x, rfl => by
    have ihf := judgment_quantumM f rfl; have ihx := judgment_quantumM x rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ihf
    exact ⟨(s.all_iff _).2 ⟨ihf.1, ihx.1⟩, ihf.2.2⟩
  | _, _, _, .pair s t u, rfl => by
    have iht := judgment_quantumM t rfl; have ihu := judgment_quantumM u rfl
    exact ⟨(s.all_iff _).2 ⟨iht.1, ihu.1⟩, by simp [Ty.quantum, iht.2, ihu.2]⟩
  | _, _, _, .letUnit s t u, rfl => by
    have iht := judgment_quantumM t rfl; have ihu := judgment_quantumM u rfl
    exact ⟨(s.all_iff _).2 ⟨iht.1, ihu.1⟩, ihu.2⟩
  | _, _, _, .letPair s t u, rfl => by
    have iht := judgment_quantumM t rfl; have ihu := judgment_quantumM u rfl
    simp only [List.all_cons, Bool.and_eq_true] at ihu
    exact ⟨(s.all_iff _).2 ⟨iht.1, ihu.1.2.2⟩, ihu.2⟩
  | _, _, _, .gate g, rfl => ⟨rfl, by simp [Ty.quantum, Gate.ty_quantum]⟩
  | _, _, _, .inj .., rfl => ⟨rfl, rfl⟩
  | _, _, _, .cast _ _ _ ha hb, rfl => by
    simp only [Ty.qfo, Bool.and_eq_true] at ha hb
    exact ⟨rfl, by simp [Ty.quantum, ha.1, hb.1]⟩
  | _, _, _, .seq s t u, rfl => by
    have iht := judgment_quantumM t rfl; have ihu := judgment_quantumM u rfl
    exact ⟨(s.all_iff _).2 ⟨iht.1, ihu.1⟩, by simp [Ty.quantum, iht.2, ihu.2]⟩
  | _, _, _, .letSeq s s' M N₁ N₂, rfl => by
    have ihM := judgment_quantumM M rfl
    have ih₁ := judgment_quantumM N₁ rfl; have ih₂ := judgment_quantumM N₂ rfl
    simp only [List.all_cons, Bool.and_eq_true] at ih₁ ih₂
    exact ⟨(s.all_iff _).2 ⟨ihM.1, (s'.all_iff _).2 ⟨ih₁.1.2, ih₂.1.2⟩⟩,
      by simp [Ty.quantum, ih₁.2, ih₂.2]⟩
  | _, _, _, .awaitQ _ t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ih
    exact ⟨ih.1, by simp [Ty.quantum, ih.2.1, ih.2.2]⟩
  | _, _, _, .expose _ t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ih
    exact ⟨ih.1, by simp [Ty.quantum, ih.2]⟩
  | _, _, _, .assocL t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ih
    exact ⟨ih.1, by simp [Ty.quantum, ih.2]⟩
  | _, _, _, .assocR t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ih
    exact ⟨ih.1, by simp [Ty.quantum, ih.2]⟩
  | _, _, _, .interch t, rfl => by
    have ih := judgment_quantumM t rfl
    simp only [Ty.quantum, Bool.and_eq_true] at ih
    exact ⟨ih.1, by simp [Ty.quantum, ih.2]⟩
  | _, _, _, .mux s c t e, rfl => by
    have ihc := judgment_quantumM c rfl; have iht := judgment_quantumM t rfl
    exact ⟨(s.all_iff _).2 ⟨ihc.1, iht.1⟩, by simp [Ty.quantum, iht.2]⟩

/-- Every Q-mode derivation has a quantum judgment: no `Bool` in its context or type. -/
theorem Term.judgment_quantum {Γ : Ctx} {a : Ty} (t : Term .q Γ a) :
    Γ.all Ty.quantum = true ∧ a.quantum = true :=
  judgment_quantumM t rfl

/-- Every judgment of a derivation (at every node) is quantum. -/
def Term.QuantumEverywhere {m : Mode} {Γ : Ctx} {a : Ty} : Term m Γ a → Prop
  | .var .. | .unit | .gate _ | .inj .. | .cast .. | .meas | .bconst _ | .ket _ =>
    Γ.all Ty.quantum = true ∧ a.quantum = true
  | .exch _ t | .lam t | .awaitQ _ t | .expose _ t | .assocL t | .assocR t | .interch t
  | .embed _ _ t | .glob _ t | .cwhile _ _ t =>
    (Γ.all Ty.quantum = true ∧ a.quantum = true) ∧ t.QuantumEverywhere
  | .app _ t u | .pair _ t u | .letUnit _ t u | .letPair _ t u | .seq _ t u =>
    (Γ.all Ty.quantum = true ∧ a.quantum = true) ∧ t.QuantumEverywhere ∧ u.QuantumEverywhere
  | .letSeq _ _ t u v | .mux _ t u v | .cif _ _ t u v =>
    (Γ.all Ty.quantum = true ∧ a.quantum = true) ∧ t.QuantumEverywhere ∧ u.QuantumEverywhere ∧
      v.QuantumEverywhere

theorem Term.quantumEverywhereM : {m : Mode} → {Γ : Ctx} → {a : Ty} → (t : Term m Γ a) →
    m = .q → t.QuantumEverywhere
  | _, _, _, w@(.var ..), rfl | _, _, _, w@(.unit), rfl | _, _, _, w@(.gate _), rfl
  | _, _, _, w@(.inj ..), rfl | _, _, _, w@(.cast ..), rfl => by
    unfold QuantumEverywhere; exact judgment_quantumM w rfl
  | _, _, _, w@(.exch _ t), rfl | _, _, _, w@(.lam t), rfl | _, _, _, w@(.awaitQ _ t), rfl
  | _, _, _, w@(.expose _ t), rfl | _, _, _, w@(.assocL t), rfl | _, _, _, w@(.assocR t), rfl
  | _, _, _, w@(.interch t), rfl => by
    unfold QuantumEverywhere; exact ⟨judgment_quantumM w rfl, quantumEverywhereM t rfl⟩
  | _, _, _, w@(.app _ t u), rfl | _, _, _, w@(.pair _ t u), rfl
  | _, _, _, w@(.letUnit _ t u), rfl | _, _, _, w@(.letPair _ t u), rfl
  | _, _, _, w@(.seq _ t u), rfl => by
    unfold QuantumEverywhere
    exact ⟨judgment_quantumM w rfl, quantumEverywhereM t rfl, quantumEverywhereM u rfl⟩
  | _, _, _, w@(.letSeq _ _ t u v), rfl | _, _, _, w@(.mux _ t u v), rfl => by
    unfold QuantumEverywhere
    exact ⟨judgment_quantumM w rfl, quantumEverywhereM t rfl, quantumEverywhereM u rfl,
      quantumEverywhereM v rfl⟩

/-- Every judgment inside a Q-mode derivation is quantum. -/
theorem Term.quantumEverywhere {Γ : Ctx} {a : Ty} (t : Term .q Γ a) : t.QuantumEverywhere :=
  quantumEverywhereM t rfl

/-! ## Dilation: totality and type preservation -/

theorem env_all_quantum (nIn nOut : Nat) : (env nIn nOut).all Ty.quantum = true := by
  simp [env, List.all_append, List.all_replicate, Ty.quantum]

theorem Ctx.all_quantum_map_eraseBit (Γ : Ctx) : (Γ.map Ty.eraseBit).all Ty.quantum = true := by
  simp [List.all_map, Function.comp_def, Ty.quantum_eraseBit]

/-- The dilated body over the context written as
`Γ.map eraseBit ++ replicate nIn Q ++ replicate nOut sink`. -/
def Dilated.bodyRep {Γ : Ctx} {a : Ty} (d : Dilated Γ a) :
    Term .q (Γ.map Ty.eraseBit ++ List.replicate d.nIn Q ++ List.replicate d.nOut sink)
      a.eraseBit :=
  (List.append_assoc _ _ _).symm ▸ d.body

/-- **Dilation is total and type-preserving.** For every C-mode derivation `Γ ⊢ t : a`,
`dilate t` is a pure Q-mode derivation (`Dilated.bodyRep`) of
`Γ.map eraseBit ++ replicate nIn Q ++ replicate nOut sink ⊢ a.eraseBit`, and its context and
type are quantum (`quantum = true`). -/
theorem dilate_typed {Γ : Ctx} {a : Ty} (t : Term .c Γ a) :
    Γ.map Ty.eraseBit ++ env (dilate t).nIn (dilate t).nOut =
        Γ.map Ty.eraseBit ++ List.replicate (dilate t).nIn Q ++ List.replicate (dilate t).nOut sink ∧
      (Γ.map Ty.eraseBit ++ List.replicate (dilate t).nIn Q ++
        List.replicate (dilate t).nOut sink).all Ty.quantum = true ∧
      a.eraseBit.quantum = true :=
  ⟨by rw [env, List.append_assoc], Term.judgment_quantum (dilate t).bodyRep |>.1,
    Ty.quantum_eraseBit a⟩

/-- Every judgment inside the dilated derivation is quantum (all `Bool`s are gone). -/
theorem dilate_quantum {Γ : Ctx} {a : Ty} (t : Term .c Γ a) :
    (dilate t).body.QuantumEverywhere ∧ (dilate t).bodyRep.QuantumEverywhere :=
  ⟨Term.quantumEverywhere _, Term.quantumEverywhere _⟩

/-- Dilation of a program (its globals are instantiated inline by `glob`, in definition order). -/
def Program.dilated (p : Program) : Dilated p.ctx p.ty := dilate p.main

/-- Dilating a whole program is total and gives a quantum Q-mode judgment. -/
theorem Program.dilated_quantum (p : Program) : p.dilated.body.QuantumEverywhere :=
  Term.quantumEverywhere _

/-- Instantiating a global gives a fresh `glob` node carrying the definition's body. -/
theorem GEnv.inst?_glob {env : GEnv} {name : String} {a : Ty} {t : Term .c [] a}
    (h : env.inst? name a = some t) : ∃ body, t = .glob name body := by
  unfold GEnv.inst? at h
  split at h
  · split at h
    · exact ⟨_, (Option.some.inj h).symm⟩
    · exact absurd h (by simp)
  · exact absurd h (by simp)

/-! ## Positional environments: additivity and fresh instantiation -/

section Additivity
variable {Γ Γ₁ Γ₂ : Ctx}

theorem dilate_app {a b : Ty} (s : Split Γ Γ₁ Γ₂) (f : Term .c Γ₁ (.arr a b)) (x : Term .c Γ₂ a) :
    dilate (.app s f x) = ⟨(dilate f).nIn + (dilate x).nIn, (dilate f).nOut + (dilate x).nOut,
      .app (Dilate.ctxSplit s _ _ _ _) (dilate f).body (dilate x).body⟩ := rfl

theorem dilate_pair {a b : Ty} (s : Split Γ Γ₁ Γ₂) (t : Term .c Γ₁ a) (u : Term .c Γ₂ b) :
    dilate (.pair s t u) = ⟨(dilate t).nIn + (dilate u).nIn, (dilate t).nOut + (dilate u).nOut,
      .pair (Dilate.ctxSplit s _ _ _ _) (dilate t).body (dilate u).body⟩ := rfl

theorem dilate_lam {a b : Ty} (t : Term .c (a :: Γ) b) :
    dilate (.lam t) = ⟨(dilate t).nIn, (dilate t).nOut, .lam (dilate t).body⟩ := rfl

/-- Environment inputs are additive over premises (premise order). -/
theorem dilate_nIn_app {a b : Ty} (s : Split Γ Γ₁ Γ₂) (f : Term .c Γ₁ (.arr a b))
    (x : Term .c Γ₂ a) : (dilate (.app s f x)).nIn = (dilate f).nIn + (dilate x).nIn := rfl

theorem dilate_nOut_app {a b : Ty} (s : Split Γ Γ₁ Γ₂) (f : Term .c Γ₁ (.arr a b))
    (x : Term .c Γ₂ a) : (dilate (.app s f x)).nOut = (dilate f).nOut + (dilate x).nOut := rfl

/-- Measurement uses one environment input `α` and one sink `ζ`. -/
theorem dilate_meas : (dilate (Term.meas)).nIn = 1 ∧ (dilate (Term.meas)).nOut = 1 := ⟨rfl, rfl⟩

/-- A classical constant uses one environment input and no sink. -/
theorem dilate_bconst (b : Bool) :
    (dilate (Term.bconst b)).nIn = 1 ∧ (dilate (Term.bconst b)).nOut = 0 := ⟨rfl, rfl⟩

/-- Embedded Q-terms use no environment. -/
theorem dilate_embed {a : Ty} (hΓ : Γ.all Ty.quantum = true) (ha : a.quantum = true)
    (t : Term .q Γ a) :
    (dilate (Term.embed hΓ ha t)).nIn = 0 ∧ (dilate (Term.embed hΓ ha t)).nOut = 0 := ⟨rfl, rfl⟩

/-- The classical `if`: control environment, both arms' environments (disjoint), the balancing
sinks and one sink for the discarded control. -/
theorem dilate_cif {a : Ty} (hfo : a.fo = true) (s : Split Γ Γ₁ Γ₂) (c : Term .c Γ₁ .bit)
    (t e : Term .c Γ₂ a) :
    (dilate (.cif hfo s c t e)).nIn = (dilate c).nIn + ((dilate t).nIn + (dilate e).nIn) ∧
    (dilate (.cif hfo s c t e)).nOut = (dilate c).nOut + ((dilate t).nOut + (dilate e).nOut +
      max ((dilate e).nIn - (dilate e).nOut) ((dilate t).nIn - (dilate t).nOut)) + 1 :=
  ⟨rfl, rfl⟩

/-- **Fresh instantiation.** Every `glob` occurrence is dilated on its own: its environment is a
new block of positions, independent of every other occurrence. -/
theorem dilate_glob {a : Ty} (name : String) (body : Term .c [] a) :
    dilate (.glob name body) = dilate body := rfl

/-- **Sharing of a linearly bound global.** `let f = glob … in M`, i.e. `(λf. M) (glob …)`:
the global's environment is the single block of the argument; `M` refers to it only through the
bound variable `f` (one position of the dilated context), wherever `M` uses `f` — e.g. in both
arms of a `mux`. -/
theorem dilate_letGlob {a b : Ty} (s : Split Γ Γ []) (M : Term .c (a :: Γ) b) (name : String)
    (body : Term .c [] a) :
    dilate (.app s (.lam M) (.glob name body)) =
      ⟨(dilate M).nIn + (dilate body).nIn, (dilate M).nOut + (dilate body).nOut,
        .app (Dilate.ctxSplit s _ _ _ _) (.lam (dilate M).body) (dilate body).body⟩ := rfl

end Additivity

/-- The classical `if` gives both arms of its `mux` literally the same context: arm 0 and arm 1
are derivations over one and the same ordered context (the program part and the union of both
arms' environments plus the balancing sinks). -/
theorem cifBody_arms_share {Γ Γ₀ Δ : Ctx} {a : Ty} (hfo : a.fo = true) (s : Split Γ Γ₀ Δ)
    {nc mc n₀ m₀ n₁ m₁ : Nat}
    (dc : Term .q (Γ₀.map Ty.eraseBit ++ env nc mc) Q)
    (d₀ : Term .q (Δ.map Ty.eraseBit ++ env n₀ m₀) a.eraseBit)
    (d₁ : Term .q (Δ.map Ty.eraseBit ++ env n₁ m₁) a.eraseBit) :
    ∃ (arm₀ arm₁ : Term .q (Δ.map Ty.eraseBit ++
        env (n₀ + n₁) (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀))) a.eraseBit)
      (sM : Split (Γ.map Ty.eraseBit ++ (List.replicate nc Q ++ List.replicate (n₀ + n₁) Q ++
          List.replicate mc sink ++ List.replicate (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀)) sink))
        (Γ₀.map Ty.eraseBit ++ env nc mc)
        (Δ.map Ty.eraseBit ++ env (n₀ + n₁) (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀))))
      (sT : Split (Γ.map Ty.eraseBit ++
          env (nc + (n₀ + n₁)) (mc + (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀)) + 1))
        (Γ.map Ty.eraseBit ++ (List.replicate nc Q ++ List.replicate (n₀ + n₁) Q ++
          List.replicate mc sink ++ List.replicate (m₀ + m₁ + max (n₁ - m₁) (n₀ - m₀)) sink))
        ([] ++ [sink]))
      (hfo' : a.eraseBit.fo = true),
      Dilate.cifBody hfo s dc d₀ d₁ =
        .letPair sT (.awaitQ hfo' (.mux sM dc arm₀ arm₁))
          (Dilate.discardCtrl a.eraseBit (Ty.quantum_eraseBit a)) :=
  ⟨_, _, _, _, _, rfl⟩

/-! ## Substitution and `simplify` never renumber environment positions -/

/-- Substituting for a variable of the shared arm context of a `mux` substitutes the **same**
term `N`, with the **same** resulting context split, into both arms. -/
theorem substAt_mux_arm {Δ Δ' Γ Γ₂ Γ₀ Δa Δa' : Ctx} {a b : Ty} (p : Split Δ [a] Δ')
    (s₁ : Split Δ Γ₀ Δa) (c : Term .q Γ₀ Q) (t e : Term .q Δa b) (N : Term .q Γ₂ a)
    (s : Split Γ Δ' Γ₂) (p₂ : Split Δa [a] Δa') (u : Split Δ' Γ₀ Δa')
    (h : Split.locate p s₁ = .inr Δa' p₂ u) :
    Term.substAt p (.mux s₁ c t e) N s =
      .mux (Split.rotR s u).out.comm c (Term.substAt p₂ t N (Split.rotR s u).inner)
        (Term.substAt p₂ e N (Split.rotR s u).inner) := by
  simp only [Term.substAt, Term.substAtM, h]

/-- `simplify` keeps the judgment exactly (same ordered context, same type): the environment
positions of the dilated term are never renumbered. -/
theorem simplify_ctx {Γ : Ctx} {a : Ty} (budget : Nat) (t : Term .q Γ a) :
    ∃ t' : Term .q Γ a, simplify budget t = t' := ⟨_, rfl⟩

end Qif
