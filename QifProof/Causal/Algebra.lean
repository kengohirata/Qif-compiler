import QifProof.Linear.Basis

/-!
# Affine causal objects (generic algebra, T9)

The affine model of the `Caus` construction, over exact scalars and finite index sets.

* `FT`: a finite index type (an enumeration with the Kronecker-delta law); `DT K A` doubled
  tensors `A × A → K` (ket index, bra index) with the symmetric pairing `pr`.
* `Obj K A`: a *tight* pair of a set of states `st` and of tests `te` (each the polar of the
  other, `⟨X, E⟩ = 1`) with canonical elements.
* `atomObj` (trace-one states, the unique test `δ`), `tensorObj`, `arrObj`, `seqObj` (the BV
  sequential product; tightness is `seq_te_iff`, proved elementarily in the affine model).
* `Obj.affine`: a functional constant on the states takes the weighted value on weighted states.
* `Obj.gen`: a linear map sending a generating set into the states sends its bipolar there.
-/

namespace Qif
namespace Caus

/-- A finite index type: an enumeration satisfying the Kronecker-delta law. -/
structure FT where
  T : Type
  elems : List T
  deq : DecidableEq T
  delta : ∀ {K : Type} [Lean.Grind.CommRing K] (x₀ : T) (f : T → K),
    lsum elems (fun x => @ite K (x = x₀) (deq x x₀) (f x) 0) = f x₀

instance instDecEqFT (A : FT) : DecidableEq A.T := A.deq

section Sums
variable {K : Type} [Lean.Grind.CommRing K]

/-- `Σ_{x ∈ A} f x`. -/
def FT.sum (A : FT) (f : A.T → K) : K := lsum A.elems f

namespace FT

theorem sum_congr (A : FT) {f g : A.T → K} (h : ∀ x, f x = g x) : A.sum f = A.sum g := by
  rw [show f = g from funext h]

theorem sum_add (A : FT) (f g : A.T → K) : A.sum (fun x => f x + g x) = A.sum f + A.sum g :=
  lsum_add _ _ _

theorem sum_neg (A : FT) (f : A.T → K) : A.sum (fun x => -f x) = -A.sum f := lsum_neg _ _

theorem sum_sub (A : FT) (f g : A.T → K) : A.sum (fun x => f x - g x) = A.sum f - A.sum g := by
  have : (fun x => f x - g x) = (fun x => f x + -g x) := funext fun x => by grind
  rw [this, sum_add, sum_neg]; grind

@[simp] theorem sum_zero (A : FT) : A.sum (fun _ => (0 : K)) = 0 := lsum_zero _

theorem sum_mul_left (A : FT) (c : K) (f : A.T → K) : c * A.sum f = A.sum (fun x => c * f x) :=
  lsum_mul_left _ _ _

theorem sum_mul_right (A : FT) (c : K) (f : A.T → K) : A.sum f * c = A.sum (fun x => f x * c) :=
  lsum_mul_right _ _ _

theorem sum_comm (A B : FT) (f : A.T → B.T → K) :
    A.sum (fun a => B.sum (fun b => f a b)) = B.sum (fun b => A.sum (fun a => f a b)) :=
  lsum_comm _ _ _

/-- Exchange two double sums. -/
theorem sum_swap22 (A₁ A₂ B₁ B₂ : FT) (f : A₁.T → A₂.T → B₁.T → B₂.T → K) :
    A₁.sum (fun a => A₂.sum (fun a' => B₁.sum (fun b => B₂.sum (fun b' => f a a' b b')))) =
      B₁.sum (fun b => B₂.sum (fun b' => A₁.sum (fun a => A₂.sum (fun a' => f a a' b b')))) := by
  rw [A₁.sum_congr fun a => A₂.sum_comm _ _, A₁.sum_comm]
  refine B₁.sum_congr fun b => ?_
  rw [A₁.sum_congr fun a => A₂.sum_comm _ _, A₁.sum_comm]

theorem sum_mul_sum (A B : FT) (f : A.T → K) (g : B.T → K) :
    A.sum f * B.sum g = A.sum (fun a => B.sum (fun b => f a * g b)) :=
  lsum_mul_lsum _ _ _ _

@[simp] theorem sum_ite_eq (A : FT) (x₀ : A.T) (f : A.T → K) :
    A.sum (fun x => if x = x₀ then f x else 0) = f x₀ := A.delta x₀ f

@[simp] theorem sum_ite_eq' (A : FT) (x₀ : A.T) (f : A.T → K) :
    A.sum (fun x => if x₀ = x then f x else 0) = f x₀ := by
  rw [← A.sum_ite_eq x₀ f]
  exact A.sum_congr fun x => by by_cases h : x = x₀ <;> simp [h, Ne.symm]

theorem sum_ite_const (A : FT) (p : Prop) [Decidable p] (f : A.T → K) :
    A.sum (fun x => if p then f x else 0) = if p then A.sum f else 0 := by
  by_cases h : p <;> simp [h]

/-- Reindexing along a bijection. -/
theorem sum_bij (A B : FT) (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) (f : B.T → K) : B.sum f = A.sum (fun a => f (e a)) := by
  have step : ∀ b, f b = A.sum (fun a => if e a = b then f (e a) else 0) := by
    intro b
    have hd := A.sum_ite_eq (e' b) (fun a => f (e a))
    rw [h₂] at hd
    rw [← hd]
    exact A.sum_congr fun a => by
      by_cases h : a = e' b
      · subst h; simp [h₂]
      · have : ¬ e a = b := fun hb => h (by rw [← hb, h₁])
        simp [h, this]
  rw [B.sum_congr step, sum_comm]
  exact A.sum_congr fun a => B.sum_ite_eq' (e a) (fun _ => f (e a))

/-- The one-point index type. -/
@[reducible] def unit : FT where
  T := Unit
  elems := [()]
  deq := inferInstance
  delta := by intro K _ x₀ f; cases x₀; simp [lsum]

/-- `Fin n`. -/
@[reducible] def fin (n : Nat) : FT where
  T := Fin n
  elems := finAll n
  deq := inferInstance
  delta := fun x₀ f => fsum_ite_eq _ x₀ f

/-- Basis states of a list of wires. -/
@[reducible] def basis (xs : Ports) : FT where
  T := Basis xs
  elems := Basis.all xs
  deq := inferInstance
  delta := fun x₀ f => bsum_ite_eq xs x₀ f

/-- Products. -/
@[reducible] def prod (A B : FT) : FT where
  T := A.T × B.T
  elems := A.elems.flatMap (fun a => B.elems.map (fun b => (a, b)))
  deq := inferInstance
  delta := by
    intro K _ x₀ f
    obtain ⟨a₀, b₀⟩ := x₀
    rw [lsum_flatMap]
    simp only [lsum_map]
    have h : ∀ a, lsum B.elems (fun b => @ite K ((a, b) = (a₀, b₀))
        (instDecidableEqProd (a, b) (a₀, b₀)) (f (a, b)) 0) =
        @ite K (a = a₀) (A.deq a a₀) (f (a, b₀)) 0 := by
      intro a
      by_cases ha : a = a₀
      · subst ha
        refine Eq.trans ?_ ((B.delta b₀ (fun b => f (a, b))).trans (by simp))
        exact lsum_congr fun b _ => by simp [Prod.mk.injEq]
      · have : ∀ b, ¬ (a, b) = (a₀, b₀) := fun b e => ha (congrArg Prod.fst e)
        simp only [this, ite_false, lsum_zero]
        simp [ha]
    exact (lsum_congr fun a _ => h a).trans (A.delta a₀ (fun a => f (a, b₀)))

@[simp] theorem sum_prod (A B : FT) (f : (A.prod B).T → K) :
    (A.prod B).sum f = A.sum (fun a => B.sum (fun b => f (a, b))) :=
  (lsum_flatMap (K := K) A.elems (fun a => B.elems.map (fun b => (a, b))) f).trans
    (lsum_congr fun a _ => lsum_map B.elems (fun b => (a, b)) f)

@[simp] theorem sum_unit (f : unit.T → K) : unit.sum f = f () := K_add_zero (f ())

theorem sum_fin (n : Nat) (f : (fin n).T → K) : (fin n).sum f = fsum n f := rfl

theorem sum_basis (xs : Ports) (f : (basis xs).T → K) : (basis xs).sum f = bsum xs f := rfl

end FT

end Sums

/-- Close an equation between equally nested sums by congruence and `grind` on the summands. -/
syntax "sum_congr_grind" : tactic
macro_rules
  | `(tactic| sum_congr_grind) =>
    `(tactic| ((repeat (refine Qif.Caus.FT.sum_congr _ fun _ => ?_)) <;> grind))

/-! ## Doubled tensors -/

/-- A doubled tensor on `A`: ket index, bra index. -/
abbrev DT (K : Type) (A : FT) : Type := A.T → A.T → K

section DT
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

/-- The symmetric pairing `⟨X, E⟩ = Σᵢⱼ X i j · E i j`. -/
def pr (X E : DT K A) : K := A.sum (fun i => A.sum (fun j => X i j * E i j))

def DT.add (X Y : DT K A) : DT K A := fun i j => X i j + Y i j
def DT.sub (X Y : DT K A) : DT K A := fun i j => X i j - Y i j
def DT.smul (c : K) (X : DT K A) : DT K A := fun i j => c * X i j

/-- Matrix unit. -/
def munit (i j : A.T) : DT K A := fun a b => if a = i ∧ b = j then 1 else 0

/-- The trace test (`δ`). -/
def dlt : DT K A := fun a b => if a = b then 1 else 0

theorem pr_comm (X E : DT K A) : pr X E = pr E X := by
  unfold pr
  exact A.sum_congr fun i => A.sum_congr fun j => Lean.Grind.CommRing.mul_comm _ _

theorem pr_add_left (X Y E : DT K A) : pr (X.add Y) E = pr X E + pr Y E := by
  unfold pr DT.add
  rw [← A.sum_add]
  exact A.sum_congr fun i => by rw [← A.sum_add]; exact A.sum_congr fun j => by grind

theorem pr_sub_left (X Y E : DT K A) : pr (X.sub Y) E = pr X E - pr Y E := by
  unfold pr DT.sub
  rw [← A.sum_sub]
  exact A.sum_congr fun i => by rw [← A.sum_sub]; exact A.sum_congr fun j => by grind

theorem pr_smul_left (c : K) (X E : DT K A) : pr (X.smul c) E = c * pr X E := by
  unfold pr DT.smul
  rw [A.sum_mul_left]
  exact A.sum_congr fun i => by rw [A.sum_mul_left]; exact A.sum_congr fun j => by grind

theorem pr_add_right (X E F : DT K A) : pr X (E.add F) = pr X E + pr X F := by
  rw [pr_comm, pr_add_left, pr_comm E, pr_comm F]

theorem pr_sub_right (X E F : DT K A) : pr X (E.sub F) = pr X E - pr X F := by
  rw [pr_comm, pr_sub_left, pr_comm E, pr_comm F]

theorem pr_smul_right (c : K) (X E : DT K A) : pr X (E.smul c) = c * pr X E := by
  rw [pr_comm, pr_smul_left, pr_comm]

@[simp] theorem pr_munit_right (X : DT K A) (i j : A.T) : pr X (munit i j) = X i j := by
  unfold pr munit
  have : ∀ a, A.sum (fun b => X a b * (if a = i ∧ b = j then 1 else 0)) =
      if a = i then X a j else 0 := by
    intro a
    by_cases ha : a = i
    · subst ha; simp
    · simp [ha]
  rw [A.sum_congr this, A.sum_ite_eq]

@[simp] theorem pr_munit_left (X : DT K A) (i j : A.T) : pr (munit i j) X = X i j := by
  rw [pr_comm, pr_munit_right]

theorem pr_dlt (X : DT K A) : pr X dlt = A.sum (fun i => X i i) := by
  unfold pr dlt
  exact A.sum_congr fun i => by simp

omit [Lean.Grind.CommRing K] in
/-- Two doubled tensors agreeing entrywise are equal. -/
theorem DT.ext {X Y : DT K A} (h : ∀ i j, X i j = Y i j) : X = Y := funext fun i => funext (h i)

/-! ### Products and contractions -/

/-- `X ⊠ Y`. -/
def tp (X : DT K A) (Y : DT K B) : DT K (A.prod B) := fun p q => X p.1 q.1 * Y p.2 q.2

/-- The `B`-slice of `h` at `A`-indices `(i, i')`. -/
def slice (h : DT K (A.prod B)) (i i' : A.T) : DT K B := fun j j' => h (i, j) (i', j')

/-- The `A`-slice of `h` at `B`-indices `(j, j')`. -/
def sliceR (h : DT K (A.prod B)) (j j' : B.T) : DT K A := fun i i' => h (i, j) (i', j')

/-- Contract the `B` part with `π`. -/
def contrR (h : DT K (A.prod B)) (π : DT K B) : DT K A := fun i i' => pr (slice h i i') π

/-- Contract the `A` part with `x`. -/
def contrL (h : DT K (A.prod B)) (x : DT K A) : DT K B := fun j j' => pr (sliceR h j j') x

theorem pr_prod (h E : DT K (A.prod B)) :
    pr h E = A.sum (fun i => A.sum (fun i' => pr (slice h i i') (slice E i i'))) := by
  simp only [pr, slice, FT.sum_prod]
  exact A.sum_congr fun i => B.sum_comm A _

theorem pr_prod' (h E : DT K (A.prod B)) :
    pr h E = B.sum (fun j => B.sum (fun j' => pr (sliceR h j j') (sliceR E j j'))) := by
  simp only [pr, sliceR, FT.sum_prod]
  rw [FT.sum_comm A B]
  exact B.sum_congr fun b => (A.sum_congr fun a => FT.sum_comm A B _).trans (FT.sum_comm A B _)

theorem pr_tp (X E : DT K A) (Y F : DT K B) : pr (tp X Y) (tp E F) = pr X E * pr Y F := by
  rw [pr_prod]
  simp only [pr, slice, tp, FT.sum_mul_right]
  simp only [FT.sum_mul_left]
  sum_congr_grind

theorem pr_tp_left (x : DT K A) (Y : DT K B) (E : DT K (A.prod B)) :
    pr (tp x Y) E = pr x (contrR E Y) := by
  rw [pr_prod]
  simp only [pr, contrR, slice, tp, FT.sum_mul_left]
  sum_congr_grind

theorem pr_tp_right (X : DT K A) (y : DT K B) (E : DT K (A.prod B)) :
    pr (tp X y) E = pr y (contrL E X) := by
  rw [pr_prod']
  simp only [pr, contrL, sliceR, tp, FT.sum_mul_left]
  sum_congr_grind

theorem contrR_tp (x : DT K A) (y π : DT K B) :
    contrR (tp x y) π = fun i i' => x i i' * pr y π := by
  funext i i'
  simp only [contrR, slice, tp, pr, FT.sum_mul_left]
  sum_congr_grind

theorem pr_contrR (x : DT K A) (h : DT K (A.prod B)) (π : DT K B) :
    pr x (contrR h π) = pr h (tp x π) := by
  rw [pr_comm h, pr_tp_left]

theorem contrR_apply (h : DT K (A.prod B)) (π : DT K B) (i i' : A.T) :
    contrR h π i i' = pr (slice h i i') π := rfl

theorem contrR_add (h : DT K (A.prod B)) (π ρ : DT K B) :
    contrR h (π.add ρ) = (contrR h π).add (contrR h ρ) := by
  funext i i'; exact pr_add_right _ _ _

theorem contrR_sub (h : DT K (A.prod B)) (π ρ : DT K B) :
    contrR h (π.sub ρ) = (contrR h π).sub (contrR h ρ) := by
  funext i i'; exact pr_sub_right _ _ _

theorem contrR_hadd (h g : DT K (A.prod B)) (π : DT K B) :
    contrR (h.add g) π = (contrR h π).add (contrR g π) := by
  funext i i'; exact pr_add_left (slice h i i') (slice g i i') π

theorem dlt_prod : (dlt : DT K (A.prod B)) = tp dlt dlt := by
  funext p q
  obtain ⟨i, j⟩ := p
  obtain ⟨i', j'⟩ := q
  show (if ((i, j) : A.T × B.T) = (i', j') then (1 : K) else 0) =
    (if i = i' then 1 else 0) * (if j = j' then 1 else 0)
  by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp [h₁, h₂]

end DT

/-! ## Tight objects -/

/-- A tight pair of states and tests with canonical elements. -/
structure Obj (K : Type) [Lean.Grind.CommRing K] (A : FT) where
  st : DT K A → Prop
  te : DT K A → Prop
  st_iff : ∀ X, st X ↔ ∀ E, te E → pr X E = 1
  te_iff : ∀ E, te E ↔ ∀ X, st X → pr X E = 1
  cS : DT K A
  cE : DT K A
  hS : st cS
  hE : te cE

section Obj
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

theorem Obj.pair (O : Obj K A) {X E : DT K A} (hX : O.st X) (hE : O.te E) : pr X E = 1 :=
  (O.st_iff X).1 hX E hE

/-- Swap states and tests. -/
def Obj.dual (O : Obj K A) : Obj K A where
  st := O.te
  te := O.st
  st_iff X := (O.te_iff X).trans (forall_congr' fun _ => imp_congr_right fun _ => by rw [pr_comm])
  te_iff E := (O.st_iff E).trans (forall_congr' fun _ => imp_congr_right fun _ => by rw [pr_comm])
  cS := O.cE
  cE := O.cS
  hS := O.hE
  hE := O.hS

/-- **Affine extension.**  A functional equal to `c` on all states takes the value `u·c` on every
`u`-weighted state (`⟨y, E⟩ = u` for all tests `E`). -/
theorem Obj.affine (O : Obj K A) {M : DT K A} {c : K} (hM : ∀ y, O.st y → pr y M = c) {u : K}
    {y : DT K A} (hy : ∀ E, O.te E → pr y E = u) : pr y M = u * c := by
  have hy' : O.st (y.add (O.cS.smul (1 - u))) := (O.st_iff _).2 fun E hE => by
    rw [pr_add_left, pr_smul_left, hy E hE, O.pair O.hS hE]; grind
  have h1 := hM _ hy'
  have h2 := hM _ O.hS
  rw [pr_add_left, pr_smul_left, h2] at h1
  grind

/-- Dual form of `Obj.affine`. -/
theorem Obj.affineE (O : Obj K A) {M : DT K A} {c : K} (hM : ∀ E, O.te E → pr M E = c) {u : K}
    {E : DT K A} (hE : ∀ X, O.st X → pr X E = u) : pr M E = u * c := by
  have := O.dual.affine (M := M) (c := c) (fun y hy => by rw [pr_comm]; exact hM y hy)
    (u := u) (y := E) (fun X hX => by rw [pr_comm]; exact hE X hX)
  rw [pr_comm]; exact this

/-! ### Kernel maps and the generator lemma -/

/-- **Generator lemma.**  If a linear map `L` (given by its kernel `c`) sends every element of `G`
to a state of `O`, it sends every element of the bipolar of `G` to a state. -/
theorem Obj.gen (O : Obj K B) (G : DT K A → Prop) (L : DT K A → DT K B)
    (c : B.T → B.T → DT K A) (hL : ∀ X j j', L X j j' = pr X (c j j'))
    (hG : ∀ g, G g → O.st (L g)) (X : DT K A)
    (hX : ∀ E', (∀ g, G g → pr g E' = 1) → pr X E' = 1) : O.st (L X) := by
  have adj : ∀ (Y : DT K A) (E : DT K B),
      pr (L Y) E = pr Y (fun i i' => pr (fun j j' => c j j' i i') E) := by
    intro Y E
    simp only [pr, hL, FT.sum_mul_right, FT.sum_mul_left]
    rw [FT.sum_swap22 B B A A]
    sum_congr_grind
  refine (O.st_iff _).2 fun E hE => ?_
  rw [adj]
  exact hX _ fun g hg => by rw [← adj]; exact O.pair (hG g hg) hE

end Obj


/-! ## The connectives -/

section Objects
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

/-- A functional constant on trace-one states is a multiple of `δ`. -/
theorem eq_of_trOne {M : DT K A} {c : K} (h : ∀ X : DT K A, pr X dlt = 1 → pr X M = c) :
    M = fun a b => if a = b then c else 0 := by
  have tr1 : ∀ i : A.T, pr (munit i i : DT K A) dlt = 1 := fun i => by
    rw [pr_munit_left]; simp [dlt]
  funext i j
  have hii : M i i = c := by
    have := h _ (tr1 i)
    rwa [pr_munit_left] at this
  by_cases hij : i = j
  · subst hij; simp [hii]
  · have h2 := h ((munit i i).add (munit i j)) (by
      rw [pr_add_left, tr1, pr_munit_left]; simp [dlt, hij])
    rw [pr_add_left, pr_munit_left, pr_munit_left, hii] at h2
    simp only [hij, ite_false]
    grind

/-- Atoms: trace-one states; the only test is `δ`. -/
def atomObj (A : FT) (a₀ : A.T) : Obj K A where
  st X := pr X dlt = 1
  te E := E = dlt
  st_iff X := ⟨fun h E hE => hE ▸ h, fun h => h _ rfl⟩
  te_iff E := ⟨fun hE X hX => hE ▸ hX, fun h => (eq_of_trOne (c := 1) h).trans rfl⟩
  cS := munit a₀ a₀
  cE := dlt
  hS := by rw [pr_munit_left]; simp [dlt]
  hE := rfl

/-- First-order objects: `δ` is the only test. -/
def Obj.IsFO (O : Obj K A) : Prop := ∀ E, O.te E ↔ E = dlt

theorem Obj.IsFO.st_iff {O : Obj K A} (h : O.IsFO) (X : DT K A) : O.st X ↔ pr X dlt = 1 :=
  (O.st_iff X).trans ⟨fun H => H _ ((h _).2 rfl), fun H E hE => ((h E).1 hE) ▸ H⟩

theorem atomObj_isFO (A : FT) (a₀ : A.T) : (atomObj (K := K) A a₀).IsFO := fun _ => Iff.rfl

/-- Tensor: states are the bipolar of products of states. -/
def tensorObj (O₁ : Obj K A) (O₂ : Obj K B) : Obj K (A.prod B) where
  te E := ∀ x y, O₁.st x → O₂.st y → pr (tp x y) E = 1
  st X := ∀ E, (∀ x y, O₁.st x → O₂.st y → pr (tp x y) E = 1) → pr X E = 1
  st_iff _ := Iff.rfl
  te_iff E := ⟨fun hE _ hX => hX E hE, fun h x y hx hy => h _ (fun _ hE => hE x y hx hy)⟩
  cS := tp O₁.cS O₂.cS
  cE := tp O₁.cE O₂.cE
  hS _ hE := hE _ _ O₁.hS O₂.hS
  hE x y hx hy := by rw [pr_tp, O₁.pair hx O₁.hE, O₂.pair hy O₂.hE]; exact K_mul_one 1

theorem tensorObj_tp (O₁ : Obj K A) (O₂ : Obj K B) {x : DT K A} {y : DT K B} (hx : O₁.st x)
    (hy : O₂.st y) : (tensorObj O₁ O₂).st (tp x y) := fun _ hE => hE x y hx hy

/-- Linear arrow: `St(A ⊸ B) = (St A ⊠ Te B)°`. -/
def arrObj (O₁ : Obj K A) (O₂ : Obj K B) : Obj K (A.prod B) := (tensorObj O₁ O₂.dual).dual

theorem arrObj_st (O₁ : Obj K A) (O₂ : Obj K B) (X : DT K (A.prod B)) :
    (arrObj O₁ O₂).st X ↔ ∀ x e, O₁.st x → O₂.te e → pr (tp x e) X = 1 := Iff.rfl

/-- The sequential product `S ◁ T`: contracting the second factor with any element of `T`
gives one and the same element of `S`. -/
def SeqSet (S : DT K A → Prop) (T : DT K B → Prop) (h : DT K (A.prod B)) : Prop :=
  ∃ φ, S φ ∧ ∀ π, T π → contrR h π = φ

theorem tp_seqSet {S : DT K A → Prop} {T : DT K B → Prop} {x : DT K A} {y : DT K B} (hx : S x)
    (hy : ∀ π, T π → pr y π = 1) : SeqSet S T (tp x y) :=
  ⟨x, hx, fun π hπ => by rw [contrR_tp]; funext i i'; rw [hy π hπ, K_mul_one]⟩

/-- **Self-duality of `◁`** in the affine model: `(St A ◁ Te B)° = Te A ◁ St B`. -/
theorem seq_te_iff (O₁ : Obj K A) (O₂ : Obj K B) (E : DT K (A.prod B)) :
    SeqSet O₁.te O₂.st E ↔ ∀ h, SeqSet O₁.st O₂.te h → pr h E = 1 := by
  constructor
  · rintro ⟨e, he, hE⟩ h ⟨φ, hφ, hh⟩
    have key : ∀ i i', pr (slice h i i') (slice E i i') = φ i i' * e i i' := fun i i' =>
      O₂.affine (M := slice E i i') (c := e i i')
        (fun y hy => by rw [pr_comm]; exact congrFun (congrFun (hE y hy) i) i')
        (u := φ i i') (y := slice h i i') (fun π hπ => congrFun (congrFun (hh π hπ) i) i')
    rw [pr_prod, A.sum_congr fun i => A.sum_congr fun i' => key i i']
    exact O₁.pair hφ he
  · intro H
    refine ⟨contrR E O₂.cS, ?_, fun y hy => ?_⟩
    · refine (O₁.te_iff _).2 fun x hx => ?_
      rw [pr_contrR, pr_comm]
      exact H _ (tp_seqSet hx fun π hπ => O₂.pair O₂.hS hπ)
    · funext i i'
      have h1 := H _ (tp_seqSet O₁.hS fun π hπ => O₂.pair O₂.hS hπ)
      have hh' : SeqSet O₁.st O₂.te ((tp O₁.cS O₂.cS).add (tp (munit i i') (y.sub O₂.cS))) :=
        ⟨O₁.cS, O₁.hS, fun π hπ => by
          rw [contrR_hadd, contrR_tp, contrR_tp]
          funext a b
          simp only [DT.add]
          rw [pr_sub_left, O₂.pair hy hπ, O₂.pair O₂.hS hπ]
          grind⟩
      have h2 := H _ hh'
      rw [pr_add_left, h1, pr_tp_left, pr_munit_left, contrR_sub] at h2
      simp only [DT.sub] at h2
      grind

/-- The sequential product of objects. -/
def seqObj (O₁ : Obj K A) (O₂ : Obj K B) : Obj K (A.prod B) where
  st := SeqSet O₁.st O₂.te
  te := SeqSet O₁.te O₂.st
  st_iff h := (seq_te_iff O₁.dual O₂.dual h).trans
    (forall_congr' fun _ => imp_congr_right fun _ => by rw [pr_comm])
  te_iff E := seq_te_iff O₁ O₂ E
  cS := tp O₁.cS O₂.cS
  cE := tp O₁.cE O₂.cE
  hS := tp_seqSet O₁.hS fun _ hπ => O₂.pair O₂.hS hπ
  hE := tp_seqSet O₁.hE fun _ hπ => by rw [pr_comm]; exact O₂.pair hπ O₂.hE

/-! ### First-order objects -/

theorem eq_dlt_iff (M : DT K A) : (∀ X : DT K A, pr X dlt = 1 → pr X M = 1) ↔ M = dlt :=
  ⟨fun h => (eq_of_trOne (c := 1) h).trans rfl, fun h _ hX => h ▸ hX⟩

theorem contrR_dlt_iff (E : DT K (A.prod B)) :
    (∀ y : DT K B, pr y dlt = 1 → contrR E y = dlt) ↔ E = dlt := by
  constructor
  · intro h
    funext p q
    obtain ⟨i, j⟩ := p
    obtain ⟨i', j'⟩ := q
    have hs := eq_of_trOne (M := slice E i i') (c := if i = i' then 1 else 0) fun y hy => by
      rw [pr_comm]; exact congrFun (congrFun (h y hy) i) i'
    have := congrFun (congrFun hs j) j'
    simp only [slice] at this
    rw [this]
    show _ = if ((i, j) : A.T × B.T) = (i', j') then (1 : K) else 0
    by_cases h₁ : i = i' <;> by_cases h₂ : j = j' <;> simp [h₁, h₂]
  · rintro rfl y hy
    funext i i'
    have e : slice (dlt : DT K (A.prod B)) i i' = (dlt : DT K B).smul (dlt i i') := by
      funext j j'
      simp only [slice, DT.smul]
      rw [dlt_prod]
      rfl
    rw [contrR_apply, e, pr_smul_left, pr_comm, hy, K_mul_one]

theorem tensorObj_isFO {O₁ : Obj K A} {O₂ : Obj K B} (h₁ : O₁.IsFO) (h₂ : O₂.IsFO) :
    (tensorObj O₁ O₂).IsFO := fun E => by
  show (∀ x y, O₁.st x → O₂.st y → pr (tp x y) E = 1) ↔ E = dlt
  rw [← contrR_dlt_iff]
  constructor
  · intro h y hy
    refine (eq_dlt_iff _).1 fun x hx => ?_
    rw [pr_contrR, pr_comm]
    exact h x y ((h₁.st_iff x).2 hx) ((h₂.st_iff y).2 hy)
  · intro h x y hx hy
    rw [pr_tp_left, h y ((h₂.st_iff y).1 hy)]
    exact (h₁.st_iff x).1 hx

theorem seqObj_isFO {O₁ : Obj K A} {O₂ : Obj K B} (h₁ : O₁.IsFO) (h₂ : O₂.IsFO) :
    (seqObj O₁ O₂).IsFO := fun E => by
  show (∃ e, O₁.te e ∧ ∀ y, O₂.st y → contrR E y = e) ↔ E = dlt
  rw [← contrR_dlt_iff]
  constructor
  · rintro ⟨e, he, h⟩ y hy
    rw [h y ((h₂.st_iff y).2 hy), (h₁ e).1 he]
  · intro h
    exact ⟨dlt, (h₁ _).2 rfl, fun y hy => h y ((h₂.st_iff y).1 hy)⟩

end Objects

/-! ## Transport along bijections -/

section Pull
variable {K : Type} [Lean.Grind.CommRing K] {A B : FT}

/-- Pull a doubled tensor back along `e'`. -/
def pullDT (e' : B.T → A.T) (X : DT K A) : DT K B := fun b b' => X (e' b) (e' b')

theorem pr_pullDT (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) (X E : DT K A) : pr (pullDT e' X) (pullDT e' E) = pr X E := by
  simp only [pr, pullDT]
  rw [FT.sum_bij (K := K) B A e' e h₂ h₁]
  exact B.sum_congr fun b =>
    (FT.sum_bij (K := K) B A e' e h₂ h₁ (fun j => X (e' b) j * E (e' b) j)).symm

omit [Lean.Grind.CommRing K] in
theorem pullDT_pullDT (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a) (X : DT K A) :
    pullDT e (pullDT e' X) = X := by
  funext a a'; simp only [pullDT, h₁]

/-- Transport an object along a bijection `e : A ≃ B`. -/
def Obj.pull (O : Obj K B) (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) : Obj K A where
  st X := O.st (pullDT e' X)
  te E := O.te (pullDT e' E)
  st_iff X := (O.st_iff _).trans ⟨fun H E hE => by
      rw [← pr_pullDT e e' h₁ h₂]; exact H _ hE,
    fun H E' hE' => by
      have := H (pullDT e E') (by rw [pullDT_pullDT e' e h₂]; exact hE')
      rw [← pr_pullDT e e' h₁ h₂, pullDT_pullDT e' e h₂] at this
      exact this⟩
  te_iff E := (O.te_iff _).trans ⟨fun H X hX => by
      rw [← pr_pullDT e e' h₁ h₂]; exact H _ hX,
    fun H X' hX' => by
      have := H (pullDT e X') (by rw [pullDT_pullDT e' e h₂]; exact hX')
      rw [← pr_pullDT e e' h₁ h₂, pullDT_pullDT e' e h₂] at this
      exact this⟩
  cS := pullDT e O.cS
  cE := pullDT e O.cE
  hS := by show O.st (pullDT e' (pullDT e O.cS)); rw [pullDT_pullDT e' e h₂]; exact O.hS
  hE := by show O.te (pullDT e' (pullDT e O.cE)); rw [pullDT_pullDT e' e h₂]; exact O.hE

theorem pullDT_dlt (e' : B.T → A.T) (inj : ∀ b b', e' b = e' b' → b = b') :
    pullDT e' (dlt : DT K A) = dlt := by
  funext b b'
  simp only [pullDT, dlt]
  by_cases h : b = b'
  · subst h; simp
  · have : ¬ e' b = e' b' := fun hb => h (inj _ _ hb)
    simp [h, this]

theorem Obj.pull_isFO {O : Obj K B} (e : A.T → B.T) (e' : B.T → A.T) (h₁ : ∀ a, e' (e a) = a)
    (h₂ : ∀ b, e (e' b) = b) (h : O.IsFO) : (O.pull e e' h₁ h₂).IsFO := fun E => by
  show O.te (pullDT e' E) ↔ E = dlt
  rw [h]
  constructor
  · intro hE
    rw [← pullDT_pullDT e e' h₁ E, hE]
    exact pullDT_dlt e fun a a' ha => by rw [← h₁ a, ha, h₁]
  · rintro rfl
    exact pullDT_dlt e' fun b b' hb => by rw [← h₂ b, hb, h₂]

end Pull

end Caus
end Qif
