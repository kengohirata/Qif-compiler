import QifProof.Causal.Process

/-!
# Casts preserve states (T9)

`cast a b` (for `a.norm = b.norm`) is the mixed-radix regrouping of the positive and of the
negative ports.  `St_cast`: it maps the states of `a` onto states of `b` (the proof goes through
`St a ≅ St a.norm`: `norm` only merges tensors of qudits and replaces `I` by `qudit 1`, and on
first-order types states are exactly the trace-one tensors).

* `CastAux.TIso O O' e`: the objects `O`, `O'` correspond along the bijection `e` (states to
  states by pulling back; tests then correspond by tightness).  It is closed under composition,
  inverses, duals, `tensorObj`, `seqObj`, `arrObj`, and holds between any two first-order objects.
* `CastAux.normIso`: `TObj a ≅ TObj a.norm` along the port regroupings (`rgBij`).
-/

namespace Qif
namespace Caus

open Basis (split append)

namespace CastAux

/-! ## Isomorphisms of objects along bijections -/

/-- A bijection of index types. -/
structure Bij (A B : FT) where
  f : A.T → B.T
  g : B.T → A.T
  gf : ∀ x, g (f x) = x
  fg : ∀ y, f (g y) = y

section Bij
variable {A B C A' B' : FT}

def Bij.symm (e : Bij A B) : Bij B A := ⟨e.g, e.f, e.fg, e.gf⟩

def Bij.trans (e : Bij A B) (e₂ : Bij B C) : Bij A C :=
  ⟨fun x => e₂.f (e.f x), fun z => e.g (e₂.g z), fun x => by rw [e₂.gf, e.gf],
    fun z => by rw [e.fg, e₂.fg]⟩

def Bij.prod (e₁ : Bij A A') (e₂ : Bij B B') : Bij (A.prod B) (A'.prod B') :=
  ⟨fun p => (e₁.f p.1, e₂.f p.2), fun q => (e₁.g q.1, e₂.g q.2),
    fun p => Prod.ext (e₁.gf p.1) (e₂.gf p.2), fun q => Prod.ext (e₁.fg q.1) (e₂.fg q.2)⟩

end Bij

section TIso
variable {K : Type} [Lean.Grind.CommRing K] {A B C A' B' : FT}

/-- `O ≅ O'` along `e`: the states of `O'` are the pull-backs of the states of `O`. -/
def TIso (O : Obj K A) (O' : Obj K B) (e : Bij A B) : Prop :=
  ∀ X, O.st X ↔ O'.st (pullDT e.g X)

omit [Lean.Grind.CommRing K] in
theorem pull_fg (e : Bij A B) (Y : DT K B) : pullDT e.g (pullDT e.f Y) = Y :=
  pullDT_pullDT e.g e.f e.fg Y

omit [Lean.Grind.CommRing K] in
theorem pull_gf (e : Bij A B) (X : DT K A) : pullDT e.f (pullDT e.g X) = X :=
  pullDT_pullDT e.f e.g e.gf X

theorem pr_pull (e : Bij A B) (X E : DT K A) : pr (pullDT e.g X) (pullDT e.g E) = pr X E :=
  pr_pullDT e.f e.g e.gf e.fg X E

/-- Tests correspond as well (tightness). -/
theorem TIso.te {O : Obj K A} {O' : Obj K B} {e : Bij A B} (h : TIso O O' e) (E : DT K A) :
    O.te E ↔ O'.te (pullDT e.g E) := by
  rw [O.te_iff, O'.te_iff]
  constructor
  · intro H Y hY
    have hX : O.st (pullDT e.f Y) := (h _).2 (by rw [pull_fg]; exact hY)
    have := H _ hX
    rw [← pr_pull e, pull_fg] at this
    exact this
  · intro H X hX
    rw [← pr_pull e]
    exact H _ ((h X).1 hX)

theorem TIso.symm {O : Obj K A} {O' : Obj K B} {e : Bij A B} (h : TIso O O' e) :
    TIso O' O e.symm := fun Y => by
  have := h (pullDT e.f Y)
  rw [pull_fg] at this
  exact this.symm

theorem TIso.trans {O : Obj K A} {O' : Obj K B} {O'' : Obj K C} {e : Bij A B} {e₂ : Bij B C}
    (h : TIso O O' e) (h₂ : TIso O' O'' e₂) : TIso O O'' (e.trans e₂) := fun X =>
  (h X).trans (h₂ _)

theorem TIso.congr {O : Obj K A} {O' : Obj K B} {e : Bij A B} (h : TIso O O' e) (e' : Bij A B)
    (hg : ∀ y, e.g y = e'.g y) : TIso O O' e' := fun X => by
  have : pullDT e'.g X = pullDT e.g X := by funext y y'; simp only [pullDT, hg]
  rw [this]; exact h X

theorem TIso.dual {O : Obj K A} {O' : Obj K B} {e : Bij A B} (h : TIso O O' e) :
    TIso O.dual O'.dual e := fun E => h.te E

theorem tiso_of_te {O : Obj K A} {O' : Obj K B} {e : Bij A B}
    (H : ∀ E, O.te E ↔ O'.te (pullDT e.g E)) : TIso O O' e := fun X =>
  TIso.te (O := O.dual) (O' := O'.dual) H X

theorem tiso_pull (O : Obj K B) (f : A.T → B.T) (g : B.T → A.T) (h₁ : ∀ a, g (f a) = a)
    (h₂ : ∀ b, f (g b) = b) : TIso (O.pull f g h₁ h₂) O ⟨f, g, h₁, h₂⟩ := fun _ => Iff.rfl

/-- Any two first-order objects correspond along any bijection. -/
theorem tiso_fo {O : Obj K A} {O' : Obj K B} (h : O.IsFO) (h' : O'.IsFO) (e : Bij A B) :
    TIso O O' e := fun X => by
  have hd : pullDT e.g (dlt : DT K A) = dlt := pullDT_dlt e.g fun b b' hb => by
    have := congrArg e.f hb
    rwa [e.fg, e.fg] at this
  rw [h.st_iff, h'.st_iff, ← pr_pull e X dlt, hd]

theorem tiso_tensor {O₁ : Obj K A} {O₁' : Obj K A'} {O₂ : Obj K B} {O₂' : Obj K B'}
    {e₁ : Bij A A'} {e₂ : Bij B B'} (h₁ : TIso O₁ O₁' e₁) (h₂ : TIso O₂ O₂' e₂) :
    TIso (tensorObj O₁ O₂) (tensorObj O₁' O₂') (e₁.prod e₂) := by
  refine tiso_of_te fun E => ⟨fun H => ?_, fun H => ?_⟩
  · intro x' y' hx' hy'
    have hx : O₁.st (pullDT e₁.f x') := (h₁ _).2 (by rw [pull_fg]; exact hx')
    have hy : O₂.st (pullDT e₂.f y') := (h₂ _).2 (by rw [pull_fg]; exact hy')
    have := H _ _ hx hy
    rw [← pr_pull (e₁.prod e₂)] at this
    have e : pullDT (e₁.prod e₂).g (tp (pullDT e₁.f x') (pullDT e₂.f y')) = tp x' y' := by
      show tp (pullDT e₁.g (pullDT e₁.f x')) (pullDT e₂.g (pullDT e₂.f y')) = _
      rw [pull_fg, pull_fg]
    rw [e] at this
    exact this
  · intro x y hx hy
    rw [← pr_pull (e₁.prod e₂)]
    exact H _ _ ((h₁ x).1 hx) ((h₂ y).1 hy)

theorem contrR_pull (e₁ : Bij A A') (e₂ : Bij B B') (h : DT K (A.prod B)) (π : DT K B) :
    contrR (pullDT (e₁.prod e₂).g h) (pullDT e₂.g π) = pullDT e₁.g (contrR h π) := by
  funext i i'
  exact pr_pull e₂ (slice h (e₁.g i) (e₁.g i')) π

theorem seq_mp {O₁ : Obj K A} {O₁' : Obj K A'} {O₂ : Obj K B} {O₂' : Obj K B'}
    {e₁ : Bij A A'} {e₂ : Bij B B'} (h₁ : TIso O₁ O₁' e₁) (h₂ : TIso O₂ O₂' e₂)
    (h : DT K (A.prod B)) :
    (seqObj O₁ O₂).st h → (seqObj O₁' O₂').st (pullDT (e₁.prod e₂).g h) := by
  rintro ⟨φ, hφ, hh⟩
  refine ⟨pullDT e₁.g φ, (h₁ φ).1 hφ, fun π' hπ' => ?_⟩
  have hπ : O₂.te (pullDT e₂.f π') := (h₂.te _).2 (by rw [pull_fg]; exact hπ')
  rw [← pull_fg e₂ π', contrR_pull, hh _ hπ]

theorem tiso_seq {O₁ : Obj K A} {O₁' : Obj K A'} {O₂ : Obj K B} {O₂' : Obj K B'}
    {e₁ : Bij A A'} {e₂ : Bij B B'} (h₁ : TIso O₁ O₁' e₁) (h₂ : TIso O₂ O₂' e₂) :
    TIso (seqObj O₁ O₂) (seqObj O₁' O₂') (e₁.prod e₂) := fun h =>
  ⟨seq_mp h₁ h₂ h, fun H => by
    have := seq_mp h₁.symm h₂.symm _ H
    have e : pullDT (e₁.symm.prod e₂.symm).g (pullDT (e₁.prod e₂).g h) = h :=
      pull_gf (e₁.prod e₂) h
    rw [e] at this
    exact this⟩

theorem tiso_arr {O₁ : Obj K A} {O₁' : Obj K A'} {O₂ : Obj K B} {O₂' : Obj K B'}
    {e₁ : Bij A A'} {e₂ : Bij B B'} (h₁ : TIso O₁ O₁' e₁) (h₂ : TIso O₂ O₂' e₂) :
    TIso (arrObj O₁ O₂) (arrObj O₁' O₂') (e₁.prod e₂) :=
  (tiso_tensor h₁ h₂.dual).dual

end TIso

/-! ## Regroupings of assignments -/

/-- Regroup the positive and the negative ports separately. -/
def RG {a b : Ty} (hp : ∀ s, (a.ports s).prod = (b.ports s).prod) (x : (AF a).T) : (AF b).T :=
  (Basis.regroup (hp true) x.1, Basis.regroup (hp false) x.2)

def rgBij {a b : Ty} (hp : ∀ s, (a.ports s).prod = (b.ports s).prod) : Bij (AF a) (AF b) where
  f := RG hp
  g := RG fun s => (hp s).symm
  gf _ := Prod.ext (Basis.regroup_symm _ _) (Basis.regroup_symm _ _)
  fg _ := Prod.ext (Basis.regroup_symm _ _) (Basis.regroup_symm _ _)

theorem RG_RG {a b c : Ty} (h₁ : ∀ s, (a.ports s).prod = (b.ports s).prod)
    (h₂ : ∀ s, (b.ports s).prod = (c.ports s).prod) (h₃ : ∀ s, (a.ports s).prod = (c.ports s).prod)
    (x : (AF a).T) : RG h₂ (RG h₁ x) = RG h₃ x :=
  Prod.ext (Basis.regroup_regroup _ _ _) (Basis.regroup_regroup _ _ _)

/-- Regrouping two blocks separately is regrouping the concatenation. -/
theorem regroup_append {xs ys xs' ys' : Ports} (h₁ : xs.prod = xs'.prod) (h₂ : ys.prod = ys'.prod)
    (h : (xs ++ ys).prod = (xs' ++ ys').prod) (p : Basis (xs ++ ys)) :
    append (Basis.regroup h₁ (split p).1) (Basis.regroup h₂ (split p).2) = Basis.regroup h p := by
  symm
  rw [Basis.regroup_eq_iff, Sim.flat_append, Sim.flat_regroup, Sim.flat_regroup,
    Basis.flat_split p, h₂]

section Types
variable {K : Type} [Lean.Grind.CommRing K]

theorem tiso_tensorTy {a b a' b' : Ty} (hpa : ∀ s, (a.ports s).prod = (a'.ports s).prod)
    (hpb : ∀ s, (b.ports s).prod = (b'.ports s).prod)
    (hp : ∀ s, ((Ty.tensor a b).ports s).prod = ((Ty.tensor a' b').ports s).prod)
    (ha : TIso (K := K) (TObj a) (TObj a') (rgBij hpa))
    (hb : TIso (K := K) (TObj b) (TObj b') (rgBij hpb)) :
    TIso (K := K) (TObj (.tensor a b)) (TObj (.tensor a' b')) (rgBij hp) :=
  ((tiso_pull (A := AF (.tensor a b)) (tensorObj (TObj a) (TObj b)) (tsplit a b) (tjoin a b)
      (tjoin_tsplit a b) (tsplit_tjoin a b)).trans ((tiso_tensor ha hb).trans
      (tiso_pull (A := AF (.tensor a' b')) (tensorObj (TObj a') (TObj b')) (tsplit a' b')
        (tjoin a' b') (tjoin_tsplit a' b') (tsplit_tjoin a' b')).symm)).congr _ fun y =>
    Prod.ext (regroup_append (hpa true).symm (hpb true).symm (hp true).symm y.1)
      (regroup_append (hpa false).symm (hpb false).symm (hp false).symm y.2)

theorem tiso_seqTy {a b a' b' : Ty} (hpa : ∀ s, (a.ports s).prod = (a'.ports s).prod)
    (hpb : ∀ s, (b.ports s).prod = (b'.ports s).prod)
    (hp : ∀ s, ((Ty.seq a b).ports s).prod = ((Ty.seq a' b').ports s).prod)
    (ha : TIso (K := K) (TObj a) (TObj a') (rgBij hpa))
    (hb : TIso (K := K) (TObj b) (TObj b') (rgBij hpb)) :
    TIso (K := K) (TObj (.seq a b)) (TObj (.seq a' b')) (rgBij hp) :=
  ((tiso_pull (A := AF (.seq a b)) (seqObj (TObj a) (TObj b)) (tsplit a b) (tjoin a b)
      (tjoin_tsplit a b) (tsplit_tjoin a b)).trans ((tiso_seq ha hb).trans
      (tiso_pull (A := AF (.seq a' b')) (seqObj (TObj a') (TObj b')) (tsplit a' b')
        (tjoin a' b') (tjoin_tsplit a' b') (tsplit_tjoin a' b')).symm)).congr _ fun y =>
    Prod.ext (regroup_append (hpa true).symm (hpb true).symm (hp true).symm y.1)
      (regroup_append (hpa false).symm (hpb false).symm (hp false).symm y.2)

theorem tiso_arrTy {a b a' b' : Ty} (hpa : ∀ s, (a.ports s).prod = (a'.ports s).prod)
    (hpb : ∀ s, (b.ports s).prod = (b'.ports s).prod)
    (hp : ∀ s, ((Ty.arr a b).ports s).prod = ((Ty.arr a' b').ports s).prod)
    (ha : TIso (K := K) (TObj a) (TObj a') (rgBij hpa))
    (hb : TIso (K := K) (TObj b) (TObj b') (rgBij hpb)) :
    TIso (K := K) (TObj (.arr a b)) (TObj (.arr a' b')) (rgBij hp) :=
  ((tiso_pull (A := AF (.arr a b)) (arrObj (TObj a) (TObj b)) (asplit a b) (ajoin a b)
      (ajoin_asplit a b) (asplit_ajoin a b)).trans ((tiso_arr ha hb).trans
      (tiso_pull (A := AF (.arr a' b')) (arrObj (TObj a') (TObj b')) (asplit a' b')
        (ajoin a' b') (ajoin_asplit a' b') (asplit_ajoin a' b')).symm)).congr _ fun y =>
    Prod.ext (regroup_append (hpa false).symm (hpb true).symm (hp true).symm y.1)
      (regroup_append (hpa true).symm (hpb false).symm (hp false).symm y.2)

/-- Normalisation preserves first-orderness. -/
theorem norm_fo : (a : Ty) → a.norm.fo = a.fo
  | .one => rfl
  | .bit => rfl
  | .qudit _ _ => rfl
  | .tensor a b => by
    have ha := norm_fo a
    have hb := norm_fo b
    simp only [Ty.norm]
    split
    · next e1 e2 =>
      rw [e1] at ha
      rw [e2] at hb
      simp only [Ty.fo] at ha hb ⊢
      rw [← ha, ← hb]; rfl
    · simp only [Ty.fo, ha, hb]
  | .seq a b => by simp only [Ty.norm, Ty.fo, norm_fo a, norm_fo b]
  | .arr _ _ => rfl

theorem tiso_of_fo (a c : Ty) (hc : a.norm = c) (hfo : c.fo = true)
    (hp : ∀ s, (a.ports s).prod = (c.ports s).prod) :
    TIso (K := K) (TObj a) (TObj c) (rgBij hp) :=
  tiso_fo (TObj_isFO a (by rw [← norm_fo, hc]; exact hfo)) (TObj_isFO c hfo) _

/-- **`TObj a ≅ TObj a.norm`** along the port regroupings. -/
theorem normIso : (a c : Ty) → a.norm = c → (hp : ∀ s, (a.ports s).prod = (c.ports s).prod) →
    TIso (K := K) (TObj a) (TObj c) (rgBij hp)
  | .one, c, hc, hp => tiso_of_fo _ c hc (by subst hc; rfl) hp
  | .bit, c, hc, hp => tiso_of_fo _ c hc (by subst hc; rfl) hp
  | .qudit _ _, c, hc, hp => tiso_of_fo _ c hc (by subst hc; rfl) hp
  | .tensor a b, c, hc, hp => by
    have hc0 := hc
    simp only [Ty.norm] at hc
    split at hc
    · exact tiso_of_fo _ c hc0 (by subst hc; rfl) hp
    · subst hc
      exact tiso_tensorTy (fun s => (Ty.ports_prod_norm a s).symm)
        (fun s => (Ty.ports_prod_norm b s).symm) hp (normIso a _ rfl _) (normIso b _ rfl _)
  | .seq a b, c, hc, hp => by
    simp only [Ty.norm] at hc
    subst hc
    exact tiso_seqTy (fun s => (Ty.ports_prod_norm a s).symm)
      (fun s => (Ty.ports_prod_norm b s).symm) hp (normIso a _ rfl _) (normIso b _ rfl _)
  | .arr a b, c, hc, hp => by
    simp only [Ty.norm] at hc
    subst hc
    exact tiso_arrTy (fun s => (Ty.ports_prod_norm a s).symm)
      (fun s => (Ty.ports_prod_norm b s).symm) hp (normIso a _ rfl _) (normIso b _ rfl _)

end Types

end CastAux

section
variable {K : Type} [Lean.Grind.CommRing K]

open CastAux in
/-- **Casts preserve states.** -/
theorem St_cast (a b : Ty) (h : a.norm = b.norm) (X : DT K (AF a)) :
    St a X →
      St b (fun β β' =>
        X (Basis.regroup (Ty.ports_prod_of_norm h true).symm β.1,
            Basis.regroup (Ty.ports_prod_of_norm h false).symm β.2)
          (Basis.regroup (Ty.ports_prod_of_norm h true).symm β'.1,
            Basis.regroup (Ty.ports_prod_of_norm h false).symm β'.2)) := by
  intro hX
  have hpa : ∀ s, (a.ports s).prod = (a.norm.ports s).prod := fun s =>
    (Ty.ports_prod_norm a s).symm
  have hpb : ∀ s, (b.ports s).prod = (a.norm.ports s).prod := fun s => by
    rw [h]; exact (Ty.ports_prod_norm b s).symm
  have iso := ((normIso (K := K) a _ rfl hpa).trans (normIso b _ h.symm hpb).symm).congr
    (rgBij (Ty.ports_prod_of_norm h)) fun γ => RG_RG _ _ _ γ
  exact (iso X).1 hX

end

end Caus
end Qif
