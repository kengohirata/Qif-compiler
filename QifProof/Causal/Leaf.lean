import QifProof.Causal.Process

/-!
# Per-leaf states, tests and channels (T9)

* `leafSt_st` (Lemma 2): a trace-one state on every positive leaf, tensored with `δ` on the
  negative leaves, is a state of the type; `leafTe_te`: the reversed tensor is a test.
* `chanSt_st`: per-leaf trace-preserving kernels, applied forwards on the positive leaves and
  backwards (precomposition) on the negative leaves, preserve the states of a type;
  `chanTe_te`: the adjoint action preserves the tests.
* `Chans.idc`: the identity kernels.

Both inductions on the type go through generic facts about objects: `kmap k` is the linear map
of a four-index kernel `k` (output first), `kswap k` its adjoint kernel, `kprod` the product
kernel on a product index type.  `Pres O k` (the map preserves the states of `O`) is equivalent
to `PresT O k` (the adjoint preserves the tests); it is stable under `tensorObj`, `seqObj`,
`arrObj` (the domain of an arrow takes the adjoint kernel) and transport along bijections.
-/

namespace Qif
namespace Caus

open Basis (split append)

/-! ## Kernel maps on doubled tensors -/

section KMap
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

/-- A kernel on `A`: output indices `(i, i')`, input indices `(j, j')`. -/
abbrev Ker (K : Type) (A : FT) : Type := A.T → A.T → A.T → A.T → K

/-- The linear map of a kernel. -/
def kmap (k : Ker K A) (X : DT K A) : DT K A :=
  fun i i' => A.sum (fun j => A.sum (fun j' => k i i' j j' * X j j'))

/-- The adjoint kernel. -/
def kswap (k : Ker K A) : Ker K A := fun j j' i i' => k i i' j j'

/-- The product kernel on `A × B`. -/
def kprod (k₁ : Ker K A) (k₂ : Ker K B) : Ker K (A.prod B) :=
  fun p p' q q' => k₁ p.1 p'.1 q.1 q'.1 * k₂ p.2 p'.2 q.2 q'.2

/-- A kernel transported along `e'`. -/
def kpull (e' : B.T → A.T) (k : Ker K A) : Ker K B :=
  fun p p' q q' => k (e' p) (e' p') (e' q) (e' q')

theorem pr_kmap (k : Ker K A) (X E : DT K A) : pr (kmap k X) E = pr X (kmap (kswap k) E) := by
  simp only [pr, kmap, kswap, FT.sum_mul_right, FT.sum_mul_left]
  rw [FT.sum_swap22 A A A A]
  sum_congr_grind

theorem kmap_eq_pr (k : Ker K A) (X : DT K A) (i i' : A.T) :
    kmap k X i i' = pr X (fun j j' => k i i' j j') := by
  unfold kmap pr
  exact A.sum_congr fun j => A.sum_congr fun j' => Lean.Grind.CommRing.mul_comm _ _

theorem kmap_munit (k : Ker K A) (i i' : A.T) :
    kmap (kswap k) (munit i i') = fun j j' => k i i' j j' := by
  funext j j'
  rw [kmap_eq_pr, pr_munit_left]
  rfl

theorem kmap_tp (k₁ : Ker K A) (k₂ : Ker K B) (x : DT K A) (y : DT K B) :
    kmap (kprod k₁ k₂) (tp x y) = tp (kmap k₁ x) (kmap k₂ y) := by
  funext p p'
  rw [kmap_eq_pr]
  show pr (tp x y) (tp (fun j j' => k₁ p.1 p'.1 j j') (fun j j' => k₂ p.2 p'.2 j j')) =
    kmap k₁ x p.1 p'.1 * kmap k₂ y p.2 p'.2
  rw [pr_tp, kmap_eq_pr, kmap_eq_pr]

theorem contrR_eq_pr (h : DT K (A.prod B)) (π : DT K B) (i i' : A.T) :
    contrR h π i i' = pr h (tp (munit i i') π) :=
  (pr_munit_left (contrR h π) i i').symm.trans (pr_contrR _ h π)

theorem contrR_kmap (k₁ : Ker K A) (k₂ : Ker K B) (h : DT K (A.prod B)) (π : DT K B) :
    contrR (kmap (kprod k₁ k₂) h) π = kmap k₁ (contrR h (kmap (kswap k₂) π)) := by
  funext i i'
  rw [contrR_eq_pr, pr_kmap, kmap_eq_pr, pr_comm (contrR h _), pr_contrR]
  show pr h (kmap (kprod (kswap k₁) (kswap k₂)) (tp (munit i i') π)) = _
  rw [kmap_tp, kmap_munit]

theorem kmap_pull (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) (k : Ker K A) (X : DT K A) :
    pullDT e' (kmap k X) = kmap (kpull e' k) (pullDT e' X) := by
  funext p p'
  show A.sum (fun j => A.sum (fun j' => k (e' p) (e' p') j j' * X j j')) =
    B.sum (fun q => B.sum (fun q' => k (e' p) (e' p') (e' q) (e' q') * X (e' q) (e' q')))
  rw [FT.sum_bij B A e' e h₂ h₁]
  exact B.sum_congr fun q => FT.sum_bij B A e' e h₂ h₁ _

/-- The map of `k` preserves the states of `O`. -/
def Pres (O : Obj K A) (k : Ker K A) : Prop := ∀ X, O.st X → O.st (kmap k X)

/-- The adjoint map of `k` preserves the tests of `O`. -/
def PresT (O : Obj K A) (k : Ker K A) : Prop := ∀ E, O.te E → O.te (kmap (kswap k) E)

theorem presT_of_pres {O : Obj K A} {k : Ker K A} (h : Pres O k) : PresT O k := fun E hE =>
  (O.te_iff _).2 fun X hX => by rw [← pr_kmap]; exact O.pair (h X hX) hE

theorem pres_of_presT {O : Obj K A} {k : Ker K A} (h : PresT O k) : Pres O k := fun X hX =>
  (O.st_iff _).2 fun E hE => by rw [pr_kmap]; exact O.pair hX (h E hE)

theorem pres_atom (A : FT) (a₀ : A.T) (k : Ker K A)
    (hk : ∀ j j', A.sum (fun i => k i i j j') = dlt j j') : Pres (atomObj A a₀) k := by
  intro X hX
  show pr (kmap k X) dlt = 1
  have e : kmap (kswap k) (dlt : DT K A) = dlt := by
    funext j j'
    simp only [kmap, kswap, dlt, K_mul_ite, K_mul_one, K_mul_zero, FT.sum_ite_eq']
    exact hk j j'
  rw [pr_kmap, e]
  exact hX

theorem pres_tensor {O₁ : Obj K A} {O₂ : Obj K B} {k₁ : Ker K A} {k₂ : Ker K B}
    (h₁ : Pres O₁ k₁) (h₂ : Pres O₂ k₂) : Pres (tensorObj O₁ O₂) (kprod k₁ k₂) := by
  refine pres_of_presT fun E hE => ?_
  show ∀ x y, O₁.st x → O₂.st y → pr (tp x y) (kmap (kswap (kprod k₁ k₂)) E) = 1
  intro x y hx hy
  rw [← pr_kmap, kmap_tp]
  exact hE _ _ (h₁ x hx) (h₂ y hy)

theorem pres_seq {O₁ : Obj K A} {O₂ : Obj K B} {k₁ : Ker K A} {k₂ : Ker K B}
    (h₁ : Pres O₁ k₁) (h₂ : PresT O₂ k₂) : Pres (seqObj O₁ O₂) (kprod k₁ k₂) := by
  rintro h ⟨φ, hφ, hh⟩
  exact ⟨kmap k₁ φ, h₁ φ hφ, fun π hπ => by rw [contrR_kmap, hh _ (h₂ π hπ)]⟩

theorem pres_arr {O₁ : Obj K A} {O₂ : Obj K B} {k₁ : Ker K A} {k₂ : Ker K B}
    (h₁ : Pres O₁ (kswap k₁)) (h₂ : PresT O₂ k₂) : Pres (arrObj O₁ O₂) (kprod k₁ k₂) := by
  intro X hX
  refine (arrObj_st _ _ _).2 fun x e hx he => ?_
  rw [pr_comm, pr_kmap, pr_comm]
  show pr (kmap (kprod (kswap k₁) (kswap k₂)) (tp x e)) X = 1
  rw [kmap_tp]
  exact (arrObj_st _ _ _).1 hX _ _ (h₁ x hx) (h₂ e he)

theorem pres_pull (O : Obj K B) (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) (k : Ker K A) (k' : Ker K B)
    (hk : ∀ p p' q q', k (e' p) (e' p') (e' q) (e' q') = k' p p' q q')
    (h : Pres O k') : Pres (O.pull e e' h₁ h₂) k := by
  intro X hX
  show O.st (pullDT e' (kmap k X))
  have ek : kpull e' k = k' :=
    funext fun p => funext fun p' => funext fun q => funext fun q' => hk p p' q q'
  rw [kmap_pull e e' h₁ h₂, ek]
  exact h _ hX

end KMap

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- Lemma 2 states: the per-leaf states `τ` on the positive leaves, `δ` on the negative leaves. -/
def leafSt {a : Ty} (τ : PState K (a.ports true)) : DT K (AF a) :=
  fun β β' => τ.eval β.1 β'.1 * (if β.2 = β'.2 then 1 else 0)

/-- Lemma 2 tests: `δ` on the positive leaves, the per-leaf states `τ` on the negative leaves. -/
def leafTe {a : Ty} (τ : PState K (a.ports false)) : DT K (AF a) :=
  fun β β' => (if β.1 = β'.1 then 1 else 0) * τ.eval β.2 β'.2

/-! ### Lemma 2: the decomposition along the connectives -/

theorem ite_append {xs ys : Ports} (c c' : Basis xs) (d d' : Basis ys) :
    (if append c d = append c' d' then (1 : K) else 0) =
      (if c = c' then 1 else 0) * (if d = d' then 1 else 0) := by
  by_cases h1 : c = c' <;> by_cases h2 : d = d' <;> simp [Basis.append_inj, h1, h2]

theorem leafSt_atom {xs : Ports} (τ : PState K xs) :
    pr (A := (FT.basis xs).prod (FT.basis []))
      (fun β β' => τ.eval β.1 β'.1 * (if β.2 = β'.2 then (1 : K) else 0)) dlt = 1 := by
  rw [pr_dlt, FT.sum_prod]
  show bsum xs (fun b => bsum [] (fun u => τ.eval b b * (if u = u then (1 : K) else 0))) = 1
  have e : ∀ b : Basis xs,
      bsum [] (fun u => τ.eval b b * (if u = u then (1 : K) else 0)) = τ.eval b b :=
    fun b => by simp
  rw [bsum_congr e]
  exact loop_ptrace τ

theorem leafTe_atom {xs : Ports} (τ : PState K []) :
    (fun (β β' : ((FT.basis xs).prod (FT.basis [])).T) =>
      (if β.1 = β'.1 then (1 : K) else 0) * τ.eval β.2 β'.2) = dlt := by
  funext β β'
  obtain ⟨b, u⟩ := β
  obtain ⟨b', u'⟩ := β'
  cases u; cases u'
  show (if b = b' then (1 : K) else 0) * 1 = _
  by_cases h : b = b' <;> simp [dlt, h]

theorem leafSt_tjoin (a b : Ty) (τ : PState K (a.ports true ++ b.ports true)) :
    pullDT (A := AF (.tensor a b)) (B := (AF a).prod (AF b)) (tjoin a b)
        (leafSt (a := .tensor a b) τ) =
      tp (leafSt (a := a) (loop_psplit τ).1) (leafSt (a := b) (loop_psplit τ).2) := by
  funext p p'
  show τ.eval (append p.1.1 p.2.1) (append p'.1.1 p'.2.1) *
      (if append p.1.2 p.2.2 = append p'.1.2 p'.2.2 then (1 : K) else 0) =
    ((loop_psplit τ).1.eval p.1.1 p'.1.1 * (if p.1.2 = p'.1.2 then 1 else 0)) *
      ((loop_psplit τ).2.eval p.2.1 p'.2.1 * (if p.2.2 = p'.2.2 then 1 else 0))
  rw [loop_psplit_eval, ite_append]
  grind

theorem leafSt_tjoinS (a b : Ty) (τ : PState K (a.ports true ++ b.ports true)) :
    pullDT (A := AF (.seq a b)) (B := (AF a).prod (AF b)) (tjoin a b)
        (leafSt (a := .seq a b) τ) =
      tp (leafSt (a := a) (loop_psplit τ).1) (leafSt (a := b) (loop_psplit τ).2) := by
  funext p p'
  show τ.eval (append p.1.1 p.2.1) (append p'.1.1 p'.2.1) *
      (if append p.1.2 p.2.2 = append p'.1.2 p'.2.2 then (1 : K) else 0) =
    ((loop_psplit τ).1.eval p.1.1 p'.1.1 * (if p.1.2 = p'.1.2 then 1 else 0)) *
      ((loop_psplit τ).2.eval p.2.1 p'.2.1 * (if p.2.2 = p'.2.2 then 1 else 0))
  rw [loop_psplit_eval, ite_append]
  grind

theorem leafTe_tjoin (a b : Ty) (τ : PState K (a.ports false ++ b.ports false)) :
    pullDT (A := AF (.tensor a b)) (B := (AF a).prod (AF b)) (tjoin a b)
        (leafTe (a := .tensor a b) τ) =
      tp (leafTe (a := a) (loop_psplit τ).1) (leafTe (a := b) (loop_psplit τ).2) := by
  funext p p'
  show (if append p.1.1 p.2.1 = append p'.1.1 p'.2.1 then (1 : K) else 0) *
      τ.eval (append p.1.2 p.2.2) (append p'.1.2 p'.2.2) =
    ((if p.1.1 = p'.1.1 then 1 else 0) * (loop_psplit τ).1.eval p.1.2 p'.1.2) *
      ((if p.2.1 = p'.2.1 then 1 else 0) * (loop_psplit τ).2.eval p.2.2 p'.2.2)
  rw [loop_psplit_eval, ite_append]
  grind

theorem leafTe_tjoinS (a b : Ty) (τ : PState K (a.ports false ++ b.ports false)) :
    pullDT (A := AF (.seq a b)) (B := (AF a).prod (AF b)) (tjoin a b)
        (leafTe (a := .seq a b) τ) =
      tp (leafTe (a := a) (loop_psplit τ).1) (leafTe (a := b) (loop_psplit τ).2) := by
  funext p p'
  show (if append p.1.1 p.2.1 = append p'.1.1 p'.2.1 then (1 : K) else 0) *
      τ.eval (append p.1.2 p.2.2) (append p'.1.2 p'.2.2) =
    ((if p.1.1 = p'.1.1 then 1 else 0) * (loop_psplit τ).1.eval p.1.2 p'.1.2) *
      ((if p.2.1 = p'.2.1 then 1 else 0) * (loop_psplit τ).2.eval p.2.2 p'.2.2)
  rw [loop_psplit_eval, ite_append]
  grind

theorem leafSt_ajoin (a b : Ty) (τ : PState K (a.ports false ++ b.ports true)) :
    pullDT (A := AF (.arr a b)) (B := (AF a).prod (AF b)) (ajoin a b)
        (leafSt (a := .arr a b) τ) =
      tp (leafTe (a := a) (loop_psplit τ).1) (leafSt (a := b) (loop_psplit τ).2) := by
  funext p p'
  show τ.eval (append p.1.2 p.2.1) (append p'.1.2 p'.2.1) *
      (if append p.1.1 p.2.2 = append p'.1.1 p'.2.2 then (1 : K) else 0) =
    ((if p.1.1 = p'.1.1 then 1 else 0) * (loop_psplit τ).1.eval p.1.2 p'.1.2) *
      ((loop_psplit τ).2.eval p.2.1 p'.2.1 * (if p.2.2 = p'.2.2 then 1 else 0))
  rw [loop_psplit_eval, ite_append]
  grind

theorem leafTe_ajoin (a b : Ty) (τ : PState K (a.ports true ++ b.ports false)) :
    pullDT (A := AF (.arr a b)) (B := (AF a).prod (AF b)) (ajoin a b)
        (leafTe (a := .arr a b) τ) =
      tp (leafSt (a := a) (loop_psplit τ).1) (leafTe (a := b) (loop_psplit τ).2) := by
  funext p p'
  show (if append p.1.2 p.2.1 = append p'.1.2 p'.2.1 then (1 : K) else 0) *
      τ.eval (append p.1.1 p.2.2) (append p'.1.1 p'.2.2) =
    ((loop_psplit τ).1.eval p.1.1 p'.1.1 * (if p.1.2 = p'.1.2 then 1 else 0)) *
      ((if p.2.1 = p'.2.1 then 1 else 0) * (loop_psplit τ).2.eval p.2.2 p'.2.2)
  rw [loop_psplit_eval, ite_append]
  grind

/-- **Lemma 2**, states and tests simultaneously. -/
theorem leaf_both : (a : Ty) → (∀ τ : PState K (a.ports true), St a (leafSt τ)) ∧
    (∀ τ : PState K (a.ports false), Te a (leafTe τ))
  | .one => ⟨fun τ => leafSt_atom τ, fun τ => leafTe_atom τ⟩
  | .bit => ⟨fun τ => leafSt_atom τ, fun τ => leafTe_atom τ⟩
  | .qudit _ _ => ⟨fun τ => leafSt_atom τ, fun τ => leafTe_atom τ⟩
  | .tensor a b =>
    have iha := leaf_both a
    have ihb := leaf_both b
    ⟨fun τ => by
      refine (St_tensor a b _).2 ?_
      rw [leafSt_tjoin a b τ]
      exact tensorObj_tp _ _ (iha.1 _) (ihb.1 _),
     fun τ => by
      refine (Te_tensor a b _).2 ?_
      rw [leafTe_tjoin a b τ]
      show ∀ x y, (TObj a).st x → (TObj b).st y → _
      intro x y hx hy
      rw [pr_tp, (TObj a).pair hx (iha.2 _), (TObj b).pair hy (ihb.2 _), K_mul_one]⟩
  | .seq a b =>
    have iha := leaf_both a
    have ihb := leaf_both b
    ⟨fun τ => by
      refine (St_seq a b _).2 ?_
      rw [leafSt_tjoinS a b τ]
      exact tp_seqSet (iha.1 _) fun π hπ => (TObj b).pair (ihb.1 _) hπ,
     fun τ => by
      refine (Te_seq a b _).2 ?_
      rw [leafTe_tjoinS a b τ]
      exact tp_seqSet (iha.2 _) fun π hπ => by rw [pr_comm]; exact (TObj b).pair hπ (ihb.2 _)⟩
  | .arr a b =>
    have iha := leaf_both a
    have ihb := leaf_both b
    ⟨fun τ => by
      refine (St_arr a b _).2 ?_
      rw [leafSt_ajoin a b τ]
      refine (arrObj_st _ _ _).2 fun x e hx he => ?_
      rw [pr_tp, (TObj a).pair hx (iha.2 _), pr_comm e, (TObj b).pair (ihb.1 _) he, K_mul_one],
     fun τ => by
      refine (Te_arr a b _).2 ?_
      rw [leafTe_ajoin a b τ]
      exact tensorObj_tp (TObj a) (TObj b).dual (iha.1 _) (ihb.2 _)⟩

/-- **Lemma 2** (states). -/
theorem leafSt_st (a : Ty) (τ : PState K (a.ports true)) : St a (leafSt τ) := by
  exact (leaf_both a).1 τ

/-- **Lemma 2** (tests). -/
theorem leafTe_te (a : Ty) (τ : PState K (a.ports false)) : Te a (leafTe τ) := by
  exact (leaf_both a).2 τ

/-- Per-leaf kernels acting on a doubled tensor of `a`: forwards on the positive leaves
(`kp`, output index first), backwards on the negative leaves (`kn`, precomposition). -/
def chanSt {a : Ty} (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false))
    (X : DT K (AF a)) : DT K (AF a) :=
  fun β β' => (AF a).sum (fun γ => (AF a).sum (fun γ' =>
    kp.eval β.1 β'.1 γ.1 γ'.1 * kn.eval γ.2 γ'.2 β.2 β'.2 * X γ γ'))

/-- The adjoint action on tests. -/
def chanTe {a : Ty} (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false))
    (E : DT K (AF a)) : DT K (AF a) :=
  fun β β' => (AF a).sum (fun γ => (AF a).sum (fun γ' =>
    kp.eval γ.1 γ'.1 β.1 β'.1 * kn.eval β.2 β'.2 γ.2 γ'.2 * E γ γ'))

/-! ### Per-leaf kernels as kernel maps -/

/-- Split per-leaf kernels along `ws ++ xs`. -/
def chsplit : {ws xs : Ports} → Chans K (ws ++ xs) → Chans K ws × Chans K xs
  | [], _, ks => ((), ks)
  | _ :: _, _, (k, ks) => ((k, (chsplit ks).1), (chsplit ks).2)

theorem chsplit_eval : {ws xs : Ports} → (ks : Chans K (ws ++ xs)) → (o o' i i' : Basis ws) →
    (p p' j j' : Basis xs) →
    ks.eval (append o p) (append o' p') (append i j) (append i' j') =
      (chsplit ks).1.eval o o' i i' * (chsplit ks).2.eval p p' j j'
  | [], _, _, (), (), (), (), _, _, _, _ => (K_one_mul _).symm
  | _ :: _, _, (k, ks), (o, os), (o', os'), (i, is), (i', is'), p, p', j, j' => by
    show k.k o o' i i' * ks.eval (append os p) (append os' p') (append is j) (append is' j') =
      k.k o o' i i' * (chsplit ks).1.eval os os' is is' * (chsplit ks).2.eval p p' j j'
    rw [chsplit_eval ks, Lean.Grind.Semiring.mul_assoc]

/-- Products of trace-preserving kernels are trace preserving. -/
theorem chans_tp : {ws : Ports} → (ks : Chans K ws) → (i i' : Basis ws) →
    bsum ws (fun o => ks.eval o o i i') = if i = i' then 1 else 0
  | [], _, (), () => by simp [Chans.eval]
  | d :: ds, (k, ks), (i, is), (i', is') => by
    rw [bsum_cons]
    show fsum d (fun o => bsum ds (fun os => k.k o o i i' * ks.eval os os is is')) = _
    simp only [← bsum_mul_left, chans_tp ks is is']
    rw [← fsum_mul_right, k.tp]
    by_cases h1 : i = i' <;> by_cases h2 : is = is' <;> simp [h1, h2]

/-- The kernel of `chanSt`. -/
def kc {a : Ty} (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false)) : Ker K (AF a) :=
  fun β β' γ γ' => kp.eval β.1 β'.1 γ.1 γ'.1 * kn.eval γ.2 γ'.2 β.2 β'.2

theorem kc_atom_tp {xs : Ports} (kp : Chans K xs) (kn : Chans K [])
    (j j' : ((FT.basis xs).prod (FT.basis [])).T) :
    ((FT.basis xs).prod (FT.basis [])).sum
      (fun i => kp.eval i.1 i.1 j.1 j'.1 * kn.eval j.2 j'.2 i.2 i.2) = dlt j j' := by
  obtain ⟨j₁, u⟩ := j
  obtain ⟨j₁', u'⟩ := j'
  cases u; cases u'
  rw [FT.sum_prod]
  show bsum xs (fun i₁ => bsum [] (fun i₂ => kp.eval i₁ i₁ j₁ j₁' * kn.eval () () i₂ i₂)) = _
  simp only [bsum_nil]
  show bsum xs (fun i₁ => kp.eval i₁ i₁ j₁ j₁' * 1) = _
  rw [bsum_congr fun _ => K_mul_one _, chans_tp]
  by_cases h : j₁ = j₁' <;> simp [dlt, h]

theorem kc_tjoin_core {xs ys xn yn : Ports} (kp : Chans K (xs ++ ys)) (kn : Chans K (xn ++ yn))
    (p p' q q' : ((FT.basis xs).prod (FT.basis xn)).T × ((FT.basis ys).prod (FT.basis yn)).T) :
    kp.eval (append p.1.1 p.2.1) (append p'.1.1 p'.2.1) (append q.1.1 q.2.1)
        (append q'.1.1 q'.2.1) *
      kn.eval (append q.1.2 q.2.2) (append q'.1.2 q'.2.2) (append p.1.2 p.2.2)
        (append p'.1.2 p'.2.2) =
    ((chsplit kp).1.eval p.1.1 p'.1.1 q.1.1 q'.1.1 *
        (chsplit kn).1.eval q.1.2 q'.1.2 p.1.2 p'.1.2) *
      ((chsplit kp).2.eval p.2.1 p'.2.1 q.2.1 q'.2.1 *
        (chsplit kn).2.eval q.2.2 q'.2.2 p.2.2 p'.2.2) := by
  rw [chsplit_eval, chsplit_eval]
  grind

theorem kc_ajoin_core {xs ys xn yn : Ports} (kp : Chans K (xn ++ ys)) (kn : Chans K (xs ++ yn))
    (p p' q q' : ((FT.basis xs).prod (FT.basis xn)).T × ((FT.basis ys).prod (FT.basis yn)).T) :
    kp.eval (append p.1.2 p.2.1) (append p'.1.2 p'.2.1) (append q.1.2 q.2.1)
        (append q'.1.2 q'.2.1) *
      kn.eval (append q.1.1 q.2.2) (append q'.1.1 q'.2.2) (append p.1.1 p.2.2)
        (append p'.1.1 p'.2.2) =
    ((chsplit kn).1.eval q.1.1 q'.1.1 p.1.1 p'.1.1 *
        (chsplit kp).1.eval p.1.2 p'.1.2 q.1.2 q'.1.2) *
      ((chsplit kp).2.eval p.2.1 p'.2.1 q.2.1 q'.2.1 *
        (chsplit kn).2.eval q.2.2 q'.2.2 p.2.2 p'.2.2) := by
  rw [chsplit_eval, chsplit_eval]
  grind

/-- **Per-leaf kernels preserve the states of every type** (simultaneously with the tests). -/
theorem pres_kc : (a : Ty) → (kp : Chans K (a.ports true)) → (kn : Chans K (a.ports false)) →
    Pres (TObj a) (kc kp kn)
  | .one, kp, kn => pres_atom _ _ _ (kc_atom_tp kp kn)
  | .bit, kp, kn => pres_atom _ _ _ (kc_atom_tp kp kn)
  | .qudit _ _, kp, kn => pres_atom _ _ _ (kc_atom_tp kp kn)
  | .tensor a b, kp, kn =>
    have h₁ := pres_kc a (chsplit (ws := a.ports true) (xs := b.ports true) kp).1
      (chsplit (ws := a.ports false) (xs := b.ports false) kn).1
    have h₂ := pres_kc b (chsplit (ws := a.ports true) (xs := b.ports true) kp).2
      (chsplit (ws := a.ports false) (xs := b.ports false) kn).2
    by
      refine pres_pull (tensorObj (TObj a) (TObj b)) (tsplit a b) (tjoin a b) (tjoin_tsplit a b)
        (tsplit_tjoin a b) (kc kp kn) _ ?_ (pres_tensor h₁ h₂)
      intro p p' q q'
      exact kc_tjoin_core (xs := a.ports true) (ys := b.ports true)
        (xn := a.ports false) (yn := b.ports false) kp kn p p' q q'
  | .seq a b, kp, kn =>
    have h₁ := pres_kc a (chsplit (ws := a.ports true) (xs := b.ports true) kp).1
      (chsplit (ws := a.ports false) (xs := b.ports false) kn).1
    have h₂ := pres_kc b (chsplit (ws := a.ports true) (xs := b.ports true) kp).2
      (chsplit (ws := a.ports false) (xs := b.ports false) kn).2
    by
      refine pres_pull (seqObj (TObj a) (TObj b)) (tsplit a b) (tjoin a b) (tjoin_tsplit a b)
        (tsplit_tjoin a b) (kc kp kn) _ ?_ (pres_seq h₁ (presT_of_pres h₂))
      intro p p' q q'
      exact kc_tjoin_core (xs := a.ports true) (ys := b.ports true)
        (xn := a.ports false) (yn := b.ports false) kp kn p p' q q'
  | .arr a b, kp, kn =>
    have h₁ := pres_kc a (chsplit (ws := a.ports true) (xs := b.ports false) kn).1
      (chsplit (ws := a.ports false) (xs := b.ports true) kp).1
    have h₂ := pres_kc b (chsplit (ws := a.ports false) (xs := b.ports true) kp).2
      (chsplit (ws := a.ports true) (xs := b.ports false) kn).2
    by
      refine pres_pull (arrObj (TObj a) (TObj b)) (asplit a b) (ajoin a b) (ajoin_asplit a b)
        (asplit_ajoin a b) (kc kp kn) _ ?_
        (pres_arr (k₁ := kswap (kc (chsplit (ws := a.ports true) (xs := b.ports false) kn).1
          (chsplit (ws := a.ports false) (xs := b.ports true) kp).1)) h₁ (presT_of_pres h₂))
      intro p p' q q'
      exact kc_ajoin_core (xs := a.ports true) (ys := b.ports true)
        (xn := a.ports false) (yn := b.ports false) kp kn p p' q q'

theorem pr_chanSt {a : Ty} (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false))
    (X E : DT K (AF a)) : pr (chanSt kp kn X) E = pr X (chanTe kp kn E) := by
  exact pr_kmap (kc kp kn) X E

/-- **Per-leaf trace-preserving kernels preserve states.** -/
theorem chanSt_st (a : Ty) (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false))
    (X : DT K (AF a)) (hX : St a X) : St a (chanSt kp kn X) := by
  exact pres_kc a kp kn X hX

/-- **... and their adjoints preserve tests.** -/
theorem chanTe_te (a : Ty) (kp : Chans K (a.ports true)) (kn : Chans K (a.ports false))
    (E : DT K (AF a)) (hE : Te a E) : Te a (chanTe kp kn E) := by
  exact presT_of_pres (pres_kc a kp kn) E hE

/-- The identity kernel on one wire. -/
def TPK.idk (d : Nat) : TPK K d where
  k o o' i i' := if o = i ∧ o' = i' then 1 else 0
  tp i i' := by
    have e : ∀ o : Fin d, (if o = i ∧ o = i' then (1 : K) else 0) =
        if o = i then (if i = i' then 1 else 0) else 0 := by
      intro o
      by_cases h1 : o = i <;> by_cases h2 : i = i' <;> simp [h1, h2]
    show fsum d (fun o => if o = i ∧ o = i' then (1 : K) else 0) = _
    rw [fsum_congr e, fsum_ite_eq]

/-- Identity kernels on every leaf. -/
def Chans.idc : (ws : Ports) → Chans K ws
  | [] => ()
  | d :: ds => (TPK.idk d, Chans.idc ds)

theorem Chans.idc_eval : (ws : Ports) → (o o' i i' : Basis ws) →
    (Chans.idc ws : Chans K ws).eval o o' i i' = if o = i ∧ o' = i' then 1 else 0 := by
  intro ws
  induction ws with
  | nil => intro o o' i i'; simp [Chans.eval]
  | cons d ds ih =>
    intro o o' i i'
    obtain ⟨o, os⟩ := o
    obtain ⟨o', os'⟩ := o'
    obtain ⟨i, is⟩ := i
    obtain ⟨i', is'⟩ := i'
    show (TPK.idk d : TPK K d).k o o' i i' * (Chans.idc ds : Chans K ds).eval os os' is is' = _
    rw [ih]
    show (if o = i ∧ o' = i' then (1 : K) else 0) * _ = _
    by_cases h1 : o = i <;> by_cases h2 : o' = i' <;> by_cases h3 : os = is <;>
      by_cases h4 : os' = is' <;> simp [h1, h2, h3, h4]

end

end Caus
end Qif
