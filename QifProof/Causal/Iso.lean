import QifProof.Causal.Cast

/-!
# Structural inclusions between type objects (T9)

The reshaping rules of the calculus are realised by wire permutations; on states they are the
following inclusions (all transported along the assignment bijections of `QifProof/Semantics/Pure`):

* `St_await`  : `St (a ◁ b) ⊆ St (a ⊗ b)` for first-order `a`;
* `St_expose` : `St (a ⊸ (b ◁ c)) ⊆ St ((a ⊸ b) ◁ c)` for first-order `c`;
* `St_assocL`, `St_assocR`: `◁` is associative;
* `St_interch`: `St ((a ◁ c) ⊗ (b ◁ d)) ⊆ St ((a ⊗ b) ◁ (c ⊗ d))`;

Generic tools: `seq_pair` (pairing a sequential state with a sequential test) and
`tensor_weighted` (products of weighted elements are weighted).  The inclusions are first proved
for the generic objects (`IsoAux.gen_*`, on reassociated product index types) and then transported
to the objects of types along the bijections `tsplit`/`asplit` (`IsoAux.transport`).
-/

namespace Qif
namespace Caus

open Basis (split append)

section
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

/-- Pairing against a sequential test only sees the common contraction. -/
theorem seq_pair (O₂ : Obj K B) {Z : DT K (A.prod B)} {φ : DT K A}
    (hZ : ∀ π, O₂.te π → contrR Z π = φ) {E : DT K (A.prod B)} {e : DT K A}
    (hE : ∀ y, O₂.st y → contrR E y = e) : pr Z E = pr φ e := by
  have key : ∀ i i', pr (slice Z i i') (slice E i i') = φ i i' * e i i' := fun i i' =>
    O₂.affine (M := slice E i i') (c := e i i')
      (fun y hy => by rw [pr_comm]; exact congrFun (congrFun (hE y hy) i) i')
      (u := φ i i') (y := slice Z i i') (fun π hπ => congrFun (congrFun (hZ π hπ) i) i')
  rw [pr_prod, A.sum_congr fun i => A.sum_congr fun i' => key i i']
  rfl

/-- **Weighted tensor lemma.** -/
theorem tensor_weighted (O₁ : Obj K A) (O₂ : Obj K B) {x : DT K A} {y : DT K B} {u v : K}
    (hx : ∀ E, O₁.te E → pr x E = u) (hy : ∀ E, O₂.te E → pr y E = v) :
    ∀ E, (tensorObj O₁ O₂).te E → pr (tp x y) E = u * v := by
  intro E hE
  have h1 : ∀ x', O₁.st x' → pr x' (contrR E y) = v := by
    intro x' hx'
    rw [← pr_tp_left, pr_tp_right]
    have := O₂.affine (M := contrL E x') (c := 1)
      (fun y' hy' => by rw [← pr_tp_right]; exact hE x' y' hx' hy') hy
    rw [this, K_mul_one]
  rw [pr_tp_left]
  exact O₁.affine (M := contrR E y) (c := v) h1 hx

end

namespace IsoAux

open CastAux

/-! ## Reassociations of product index types -/

/-- `A × (B × C) → (A × B) × C`. -/
def ra {A B C : FT} (p : (A.prod (B.prod C)).T) : ((A.prod B).prod C).T := ((p.1, p.2.1), p.2.2)

/-- `(A × B) × C → A × (B × C)`. -/
def la {A B C : FT} (p : ((A.prod B).prod C).T) : (A.prod (B.prod C)).T := (p.1.1, (p.1.2, p.2))

/-- `(A × B) × (C × D) → (A × C) × (B × D)`. -/
def md {A B C D : FT} (p : ((A.prod B).prod (C.prod D)).T) : ((A.prod C).prod (B.prod D)).T :=
  ((p.1.1, p.2.1), (p.1.2, p.2.2))

section
variable {K : Type} [Lean.Grind.CommRing K] {A B C D : FT}

theorem sub_self' (a : K) : a - a = 0 := by grind

theorem pr_pull_la (X E : DT K (A.prod (B.prod C))) :
    pr (pullDT (la (A := A) (B := B) (C := C)) X) (pullDT la E) = pr X E :=
  pr_pullDT (A := A.prod (B.prod C)) (B := (A.prod B).prod C) ra la (fun _ => rfl) (fun _ => rfl) X E

theorem pr_pull_ra (X E : DT K ((A.prod B).prod C)) :
    pr (pullDT (ra (A := A) (B := B) (C := C)) X) (pullDT ra E) = pr X E :=
  pr_pullDT (A := (A.prod B).prod C) (B := A.prod (B.prod C)) la ra (fun _ => rfl) (fun _ => rfl) X E

theorem pr_pull_md (X E : DT K ((A.prod C).prod (B.prod D))) :
    pr (pullDT (md (A := A) (B := B) (C := C) (D := D)) X) (pullDT md E) = pr X E :=
  pr_pullDT (A := (A.prod C).prod (B.prod D)) (B := (A.prod B).prod (C.prod D)) md md
    (fun _ => rfl) (fun _ => rfl) X E

/-! ## Generic inclusions -/

/-- `expose` on generic objects (`C` first-order). -/
theorem gen_expose (OA : Obj K A) (OB : Obj K B) (OC : Obj K C) (hC : OC.IsFO)
    (X : DT K (A.prod (B.prod C))) (hX : (arrObj OA (seqObj OB OC)).st X) :
    (seqObj (arrObj OA OB) OC).st (pullDT la X) := by
  refine ⟨contrR (pullDT la X) dlt, ?_, fun π hπ => by rw [(hC π).1 hπ]⟩
  refine (arrObj_st _ _ _).2 fun x e hx he => ?_
  have hte : (seqObj OB OC).te (tp e dlt) :=
    tp_seqSet he fun π hπ => by rw [pr_comm]; exact (hC.st_iff π).1 hπ
  have h1 := (arrObj_st _ _ _).1 hX x (tp e dlt) hx hte
  have e1 : tp (tp x e) (dlt : DT K C) = pullDT la (tp x (tp e dlt)) := by
    funext p p'
    show x p.1.1 p'.1.1 * e p.1.2 p'.1.2 * dlt p.2 p'.2 =
      x p.1.1 p'.1.1 * (e p.1.2 p'.1.2 * dlt p.2 p'.2)
    exact Lean.Grind.Semiring.mul_assoc _ _ _
  rw [pr_contrR, e1, pr_pull_la, pr_comm]
  exact h1

/-- `◁` associativity, left to right. -/
theorem gen_assocL (OA : Obj K A) (OB : Obj K B) (OC : Obj K C) (X : DT K ((A.prod B).prod C))
    (hX : (seqObj (seqObj OA OB) OC).st X) :
    (seqObj OA (seqObj OB OC)).st (pullDT ra X) := by
  obtain ⟨φ, ⟨ψ, hψ, hφ⟩, hX⟩ := hX
  refine ⟨ψ, hψ, fun E hE => ?_⟩
  obtain ⟨e, he, hEe⟩ := hE
  funext i i'
  show pr (slice (pullDT ra X) i i') E = ψ i i'
  rw [seq_pair OC (Z := slice (pullDT ra X) i i') (φ := slice φ i i') (fun π hπ => ?_) hEe]
  · exact congrFun (congrFun (hφ e he) i) i'
  · funext j j'
    exact congrFun (congrFun (hX π hπ) (i, j)) (i', j')

/-- `◁` associativity, right to left. -/
theorem gen_assocR (OA : Obj K A) (OB : Obj K B) (OC : Obj K C) (X : DT K (A.prod (B.prod C)))
    (hX : (seqObj OA (seqObj OB OC)).st X) :
    (seqObj (seqObj OA OB) OC).st (pullDT la X) := by
  obtain ⟨ψ, hψ, hX⟩ := hX
  refine ⟨contrR (pullDT la X) OC.cE, ⟨ψ, hψ, fun ρ hρ => ?_⟩, fun π hπ => ?_⟩
  · have hte : (seqObj OB OC).te (tp ρ OC.cE) :=
      tp_seqSet hρ fun y hy => by rw [pr_comm]; exact OC.pair hy OC.hE
    rw [← hX _ hte]
    funext i i'
    show pr (slice (contrR (pullDT la X) OC.cE) i i') ρ = pr (slice X i i') (tp ρ OC.cE)
    rw [pr_comm (slice X i i'), pr_tp_left, pr_comm]
    rfl
  · funext p p'
    have hE0 : (seqObj OB OC).te (tp OB.cE OC.cE) := (seqObj OB OC).hE
    have hE1 : (seqObj OB OC).te ((tp OB.cE OC.cE).add (tp (munit p.2 p'.2) (π.sub OC.cE))) :=
      ⟨OB.cE, OB.hE, fun y hy => by
        rw [contrR_hadd, contrR_tp, contrR_tp]
        have h1 : pr OC.cE y = 1 := by rw [pr_comm]; exact OC.pair hy OC.hE
        have h2 : pr (π.sub OC.cE) y = 0 := by
          rw [pr_sub_left, h1, pr_comm, OC.pair hy hπ]; exact sub_self' 1
        funext b b'
        simp only [DT.add, h1, h2, K_mul_one, K_mul_zero, K_add_zero]⟩
    have e0 := congrFun (congrFun (hX _ hE0) p.1) p'.1
    have e1 := congrFun (congrFun (hX _ hE1) p.1) p'.1
    change pr (slice X p.1 p'.1) _ = _ at e0 e1
    rw [pr_add_right, e0, pr_comm, pr_tp_left, pr_munit_left, contrR_sub] at e1
    simp only [DT.sub] at e1
    show contrR (slice X p.1 p'.1) π p.2 p'.2 = contrR (slice X p.1 p'.1) OC.cE p.2 p'.2
    grind

/-- Slices of a reshuffled product. -/
theorem contrR_md_tp {OC : Obj K C} {OD : Obj K D} (x : DT K (A.prod C)) (y : DT K (B.prod D))
    (π : DT K (C.prod D)) {φx : DT K A} {φy : DT K B} (hx : ∀ E, OC.te E → contrR x E = φx)
    (hy : ∀ E, OD.te E → contrR y E = φy) (hπ : (tensorObj OC OD).te π) :
    contrR (pullDT md (tp x y)) π = tp φx φy := by
  funext p p'
  exact tensor_weighted OC OD (x := slice x p.1 p'.1) (y := slice y p.2 p'.2)
    (fun E hE => congrFun (congrFun (hx E hE) p.1) p'.1)
    (fun E hE => congrFun (congrFun (hy E hE) p.2) p'.2) π hπ

/-- The medial (interchange) inclusion on generic objects. -/
theorem gen_interch (OA : Obj K A) (OB : Obj K B) (OC : Obj K C) (OD : Obj K D)
    (X : DT K ((A.prod C).prod (B.prod D)))
    (hX : (tensorObj (seqObj OA OC) (seqObj OB OD)).st X) :
    (seqObj (tensorObj OA OB) (tensorObj OC OD)).st (pullDT md X) := by
  have hc : (tensorObj OC OD).te (tp OC.cE OD.cE) := (tensorObj OC OD).hE
  refine ⟨contrR (pullDT md X) (tp OC.cE OD.cE), fun E hE => ?_, fun π hπ => ?_⟩
  · -- the contraction with the canonical test is a state of `A ⊗ B`
    have hF : (tensorObj (seqObj OA OC) (seqObj OB OD)).te
        (pullDT md (tp E (tp OC.cE OD.cE))) := by
      intro x y hx hy
      obtain ⟨φx, hφx, hx'⟩ := hx
      obtain ⟨φy, hφy, hy'⟩ := hy
      rw [← pr_pull_md, pullDT_pullDT (A := (A.prod B).prod (C.prod D))
        (B := (A.prod C).prod (B.prod D)) md md (fun _ => rfl), ← pr_contrR, pr_comm,
        contrR_md_tp x y _ hx' hy' hc]
      exact hE φx φy hφx hφy
    have e2 : tp E (tp OC.cE OD.cE) = pullDT md (pullDT md (tp E (tp OC.cE OD.cE))) :=
      (pullDT_pullDT (A := (A.prod B).prod (C.prod D)) (B := (A.prod C).prod (B.prod D))
        md md (fun _ => rfl) _).symm
    rw [pr_comm, pr_contrR, e2, pr_pull_md]
    exact hX _ hF
  · -- independence of the test of `C ⊗ D`
    funext p p'
    have hT0 : (tensorObj (seqObj OA OC) (seqObj OB OD)).te
        (tp (tp OA.cE OC.cE) (tp OB.cE OD.cE)) := (tensorObj (seqObj OA OC) (seqObj OB OD)).hE
    have hD : ∀ x y, (seqObj OA OC).st x → (seqObj OB OD).st y →
        pr (tp x y) (pullDT md (tp (munit p p') (π.sub (tp OC.cE OD.cE)))) = 0 := by
      intro x y hx hy
      obtain ⟨φx, _, hx'⟩ := hx
      obtain ⟨φy, _, hy'⟩ := hy
      rw [← pr_pull_md, pullDT_pullDT (A := (A.prod B).prod (C.prod D))
        (B := (A.prod C).prod (B.prod D)) md md (fun _ => rfl), pr_comm, pr_tp_left, contrR_sub,
        contrR_md_tp x y _ hx' hy' hπ, contrR_md_tp x y _ hx' hy' hc]
      simp only [pr, DT.sub, sub_self', K_mul_zero, FT.sum_zero]
    have hT1 : (tensorObj (seqObj OA OC) (seqObj OB OD)).te
        ((tp (tp OA.cE OC.cE) (tp OB.cE OD.cE)).add
          (pullDT md (tp (munit p p') (π.sub (tp OC.cE OD.cE))))) := by
      intro x y hx hy
      rw [pr_add_right, hT0 x y hx hy, hD x y hx hy, K_add_zero]
    have h1 := hX _ hT1
    rw [pr_add_right, hX _ hT0] at h1
    have h0 : pr X (pullDT md (tp (munit p p') (π.sub (tp OC.cE OD.cE)))) = 0 := by grind
    rw [← pr_pull_md, pullDT_pullDT (A := (A.prod B).prod (C.prod D))
      (B := (A.prod C).prod (B.prod D)) md md (fun _ => rfl), pr_comm, pr_tp_left, pr_munit_left,
      contrR_sub] at h0
    simp only [DT.sub] at h0
    grind

/-! ## Transport to the objects of types -/

/-- Transport an inclusion of generic objects to objects corresponding to them. -/
theorem transport {A₁ A₂ F₁ F₂ : FT} {T₁ : Obj K A₁} {T₂ : Obj K A₂} {G₁ : Obj K F₁}
    {G₂ : Obj K F₂} {e₁ : Bij A₁ F₁} {e₂ : Bij A₂ F₂} (h₁ : TIso T₁ G₁ e₁) (h₂ : TIso T₂ G₂ e₂)
    (f : A₂.T → A₁.T) (r : F₂.T → F₁.T) (hc : ∀ q, f (e₂.g q) = e₁.g (r q))
    (hG : ∀ Y, G₁.st Y → G₂.st (pullDT r Y)) (X : DT K A₁) (hX : T₁.st X) :
    T₂.st (pullDT f X) := by
  refine (h₂ _).2 ?_
  have e : pullDT e₂.g (pullDT f X) = pullDT r (pullDT e₁.g X) := by
    funext q q'
    simp only [pullDT, hc]
  rw [e]
  exact hG _ ((h₁ X).1 hX)

/-- The identity bijection. -/
def Bij.refl (A : FT) : Bij A A := ⟨fun x => x, fun x => x, fun _ => rfl, fun _ => rfl⟩

theorem tiso_refl (O : Obj K A) : TIso O O (Bij.refl A) := fun _ => Iff.rfl

end

/-- The assignment bijection of `⊗` and `◁`. -/
def bT (a b : Ty) : Bij (AF (.tensor a b)) ((AF a).prod (AF b)) :=
  ⟨tsplit a b, tjoin a b, tjoin_tsplit a b, tsplit_tjoin a b⟩

/-- The assignment bijection of `⊸`. -/
def bA (a b : Ty) : Bij (AF (.arr a b)) ((AF a).prod (AF b)) :=
  ⟨asplit a b, ajoin a b, ajoin_asplit a b, asplit_ajoin a b⟩

section
variable {K : Type} [Lean.Grind.CommRing K]

theorem tiso_tensorT (a b : Ty) :
    TIso (K := K) (TObj (.tensor a b)) (tensorObj (TObj a) (TObj b)) (bT a b) :=
  tiso_pull _ _ _ _ _

theorem tiso_seqT (a b : Ty) :
    TIso (K := K) (TObj (.seq a b)) (seqObj (TObj a) (TObj b)) (bT a b) :=
  tiso_pull _ _ _ _ _

theorem tiso_arrT (a b : Ty) :
    TIso (K := K) (TObj (.arr a b)) (arrObj (TObj a) (TObj b)) (bA a b) :=
  tiso_pull _ _ _ _ _

end

end IsoAux

open IsoAux CastAux

section
variable {K : Type} [Lean.Grind.CommRing K]

theorem St_await (a b : Ty) (ha : a.fo = true) (X : DT K (AF (.seq a b))) :
    St (.seq a b) X → St (.tensor a b) X := by
  intro hX
  obtain ⟨φ, hφ, hY⟩ := (St_seq a b X).1 hX
  refine (St_tensor a b X).2 fun E hE => ?_
  have hFO := TObj_isFO (K := K) a ha
  have hc : ∀ y, (TObj b).st y → contrR E y = dlt := fun y hy =>
    (eq_dlt_iff _).1 fun x hx => by
      rw [pr_contrR, pr_comm]
      exact hE x y ((hFO.st_iff x).2 hx) hy
  exact (seq_pair (TObj b) hY hc).trans ((hFO.st_iff φ).1 hφ)

theorem St_expose (a b c : Ty) (hc : c.fo = true) (X : DT K (AF (.arr a (.seq b c)))) :
    St (.arr a (.seq b c)) X →
      St (.seq (.arr a b) c) (fun β β' =>
        X (Basis.assoc β.1, Basis.assoc β.2) (Basis.assoc β'.1, Basis.assoc β'.2)) :=
  transport ((tiso_arrT a (.seq b c)).trans (tiso_arr (tiso_refl (TObj a)) (tiso_seqT b c)))
    ((tiso_seqT (.arr a b) c).trans (tiso_seq (tiso_arrT a b) (tiso_refl (TObj c))))
    (fun β => (Basis.assoc β.1, Basis.assoc β.2)) la
    (fun _ => Prod.ext (Basis.assoc_append _ _ _) (Basis.assoc_append _ _ _))
    (gen_expose _ _ _ (TObj_isFO c hc)) X

theorem St_assocL (a b c : Ty) (X : DT K (AF (.seq (.seq a b) c))) :
    St (.seq (.seq a b) c) X →
      St (.seq a (.seq b c)) (fun β β' =>
        X (Basis.unassoc β.1, Basis.unassoc β.2) (Basis.unassoc β'.1, Basis.unassoc β'.2)) :=
  transport ((tiso_seqT (.seq a b) c).trans (tiso_seq (tiso_seqT a b) (tiso_refl (TObj c))))
    ((tiso_seqT a (.seq b c)).trans (tiso_seq (tiso_refl (TObj a)) (tiso_seqT b c)))
    (fun β => (Basis.unassoc β.1, Basis.unassoc β.2)) ra
    (fun _ => Prod.ext (Basis.unassoc_append _ _ _) (Basis.unassoc_append _ _ _))
    (gen_assocL _ _ _) X

theorem St_assocR (a b c : Ty) (X : DT K (AF (.seq a (.seq b c)))) :
    St (.seq a (.seq b c)) X →
      St (.seq (.seq a b) c) (fun β β' =>
        X (Basis.assoc β.1, Basis.assoc β.2) (Basis.assoc β'.1, Basis.assoc β'.2)) :=
  transport ((tiso_seqT a (.seq b c)).trans (tiso_seq (tiso_refl (TObj a)) (tiso_seqT b c)))
    ((tiso_seqT (.seq a b) c).trans (tiso_seq (tiso_seqT a b) (tiso_refl (TObj c))))
    (fun β => (Basis.assoc β.1, Basis.assoc β.2)) la
    (fun _ => Prod.ext (Basis.assoc_append _ _ _) (Basis.assoc_append _ _ _))
    (gen_assocR _ _ _) X

theorem St_interch (a b c d : Ty) (X : DT K (AF (.tensor (.seq a c) (.seq b d)))) :
    St (.tensor (.seq a c) (.seq b d)) X →
      St (.seq (.tensor a b) (.tensor c d)) (fun β β' =>
        X (Basis.mid β.1, Basis.mid β.2) (Basis.mid β'.1, Basis.mid β'.2)) :=
  transport ((tiso_tensorT (.seq a c) (.seq b d)).trans
      (tiso_tensor (tiso_seqT a c) (tiso_seqT b d)))
    ((tiso_seqT (.tensor a b) (.tensor c d)).trans
      (tiso_seq (tiso_tensorT a b) (tiso_tensorT c d)))
    (fun β => (Basis.mid β.1, Basis.mid β.2)) md
    (fun _ => Prod.ext (Basis.mid_append _ _ _ _) (Basis.mid_append _ _ _ _))
    (gen_interch _ _ _ _) X

end

end Caus
end Qif
