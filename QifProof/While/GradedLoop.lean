import QifProof.Linear.Mat
import Qif.Algebra.QOmega

/-!
# Graded superoperators and the `while` loop semantics

Formalizes the graded superoperator semantics of `while` (`docs/manual.md` §5):
* Linear superoperators `SuperOp K xs ys` over any `Lean.Grind.CommRing K`, with identity,
  addition, composition (`∘ₛ`), finite sums (`sum`), iterates (`pow`), and unitary/isometry
  adjoint action `adjoin U`.
* Graded families `Graded (SuperOp K xs ys)` (formal power series in the cost variable `u`),
  with degree shift `u · (-)` (`gShift`), Cauchy composition (`gComp`), and associativity.
* Well-founded graded loop fixpoint `whileLoop B D` solving
  `W(u) = u B(u) + u W(u) D(u)` (`W₀ = 0`, `W_{k+1} = B_k + Σ_{i+j=k} W_i ∘ D_j`),
  together with uniqueness (`whileLoop_unique`).
* Single-step specialization `B(u) = B₀`, `D(u) = D₀`: `W_{r+1} = B₀ ∘ D₀^r` and the
  cumulative partial return equation `returnLe (n + 1) = B₀ + returnLe n ∘ D₀`.
* Exact telescoping identity for trace-preserving steps (`telescoping_eq`) and telescoping
  upper bound for trace-non-increasing steps (`telescoping_le`), instantiated on both
  `Rat` and `QOmega`.
-/

namespace Qif
namespace While

open scoped Mat

/-! ## Linear superoperators -/

/-- A linear superoperator mapping `Mat K xs xs` to `Mat K ys ys`. -/
@[ext] structure SuperOp (K : Type) [Lean.Grind.CommRing K] (xs ys : Ports) where
  apply : Mat K xs xs → Mat K ys ys
  map_add : ∀ ρ σ, apply (ρ + σ) = apply ρ + apply σ
  map_smul : ∀ (c : K) ρ, apply (c •ₘ ρ) = c •ₘ apply ρ

namespace SuperOp

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {xs ys zs ws : Ports}

theorem zero_smul_mat (A : Mat K xs ys) : (0 : K) •ₘ A = Mat.zero := by
  ext y x; simp

theorem smul_zero_mat (c : K) : c •ₘ (Mat.zero : Mat K xs ys) = Mat.zero := by
  ext y x; simp

theorem one_smul_mat (A : Mat K xs ys) : (1 : K) •ₘ A = A := by
  ext y x; simp

theorem neg_one_smul_mat (A : Mat K xs ys) : (-1 : K) •ₘ A + A = Mat.zero := by
  ext y x; simp; grind

theorem map_zero (F : SuperOp K xs ys) : F.apply Mat.zero = Mat.zero := by
  have h := F.map_smul (0 : K) Mat.zero
  rw [zero_smul_mat, zero_smul_mat] at h
  exact h

/-- Zero superoperator. -/
def zero : SuperOp K xs ys where
  apply _ := Mat.zero
  map_add _ _ := (Mat.add_zero Mat.zero).symm
  map_smul c _ := (smul_zero_mat c).symm

/-- Identity superoperator. -/
def id (xs : Ports) : SuperOp K xs xs where
  apply ρ := ρ
  map_add _ _ := rfl
  map_smul _ _ := rfl

/-- Sum of superoperators. -/
def add (F G : SuperOp K xs ys) : SuperOp K xs ys where
  apply ρ := F.apply ρ + G.apply ρ
  map_add ρ σ := by
    rw [F.map_add, G.map_add]
    ext y x; simp only [Mat.add_apply]; grind
  map_smul c ρ := by
    rw [F.map_smul, G.map_smul, Mat.smul_add]

instance : Add (SuperOp K xs ys) := ⟨add⟩

/-- Scalar multiple of a superoperator. -/
def smul (c : K) (F : SuperOp K xs ys) : SuperOp K xs ys where
  apply ρ := c •ₘ F.apply ρ
  map_add ρ σ := by rw [F.map_add, Mat.smul_add]
  map_smul d ρ := by
    rw [F.map_smul]
    ext y x; simp only [Mat.smul_apply]; grind

/-- Right-to-left composition `G ∘ₛ F` (first `F`, then `G`). -/
def comp (G : SuperOp K ys zs) (F : SuperOp K xs ys) : SuperOp K xs zs where
  apply ρ := G.apply (F.apply ρ)
  map_add ρ σ := by rw [F.map_add, G.map_add]
  map_smul c ρ := by rw [F.map_smul, G.map_smul]

scoped infixr:80 " ∘ₛ " => SuperOp.comp

@[simp] theorem zero_apply (ρ : Mat K xs xs) : (zero : SuperOp K xs ys).apply ρ = Mat.zero := rfl
@[simp] theorem id_apply (ρ : Mat K xs xs) : (id xs : SuperOp K xs xs).apply ρ = ρ := rfl
@[simp] theorem add_apply (F G : SuperOp K xs ys) (ρ : Mat K xs xs) :
    (F + G).apply ρ = F.apply ρ + G.apply ρ := rfl
@[simp] theorem add_apply' (F G : SuperOp K xs ys) (ρ : Mat K xs xs) :
    (add F G).apply ρ = F.apply ρ + G.apply ρ := rfl
@[simp] theorem smul_apply (c : K) (F : SuperOp K xs ys) (ρ : Mat K xs xs) :
    (smul c F).apply ρ = c •ₘ F.apply ρ := rfl
@[simp] theorem comp_apply (G : SuperOp K ys zs) (F : SuperOp K xs ys) (ρ : Mat K xs xs) :
    (G ∘ₛ F).apply ρ = G.apply (F.apply ρ) := rfl

@[simp] theorem add_zero (F : SuperOp K xs ys) : F + zero = F := by
  ext ρ y x; simp

@[simp] theorem zero_add (F : SuperOp K xs ys) : zero + F = F := by
  ext ρ y x; simp

theorem add_comm (F G : SuperOp K xs ys) : F + G = G + F := by
  ext ρ y x; simp; grind

theorem add_assoc (F G H : SuperOp K xs ys) : (F + G) + H = F + (G + H) := by
  ext ρ y x; simp; grind

theorem comp_assoc (H : SuperOp K zs ws) (G : SuperOp K ys zs) (F : SuperOp K xs ys) :
    (H ∘ₛ G) ∘ₛ F = H ∘ₛ (G ∘ₛ F) := rfl

@[simp] theorem id_comp (F : SuperOp K xs ys) : id ys ∘ₛ F = F := rfl
@[simp] theorem comp_id (F : SuperOp K xs ys) : F ∘ₛ id xs = F := rfl

@[simp] theorem zero_comp (F : SuperOp K xs ys) : (zero : SuperOp K ys zs) ∘ₛ F = zero := rfl

@[simp] theorem comp_zero (G : SuperOp K ys zs) : G ∘ₛ (zero : SuperOp K xs ys) = zero := by
  ext ρ y x; simp [G.map_zero]

theorem add_comp (G₁ G₂ : SuperOp K ys zs) (F : SuperOp K xs ys) :
    (G₁ + G₂) ∘ₛ F = G₁ ∘ₛ F + G₂ ∘ₛ F := rfl

theorem comp_add (G : SuperOp K ys zs) (F₁ F₂ : SuperOp K xs ys) :
    G ∘ₛ (F₁ + F₂) = G ∘ₛ F₁ + G ∘ₛ F₂ := by
  ext ρ y x; simp [G.map_add]

/-- Finite sum `Σ_{i < n} f i` of superoperators. -/
def sum : (n : Nat) → (Fin n → SuperOp K xs ys) → SuperOp K xs ys
  | 0, _ => zero
  | n + 1, f => sum n (fun i => f i.castSucc) + f (Fin.last n)

@[simp] theorem sum_zero_dim (f : Fin 0 → SuperOp K xs ys) : sum 0 f = zero := rfl

theorem sum_succ' (n : Nat) (f : Fin (n + 1) → SuperOp K xs ys) :
    sum (n + 1) f = sum n (fun i => f i.castSucc) + f (Fin.last n) := rfl

theorem sum_succ (n : Nat) (f : Fin (n + 1) → SuperOp K xs ys) :
    sum (n + 1) f = f 0 + sum n (fun i => f i.succ) := by
  induction n with
  | zero =>
    rw [sum_succ', sum_zero_dim, sum_zero_dim, zero_add, add_zero]
    rfl
  | succ n ih =>
    rw [sum_succ', ih (fun i => f i.castSucc), sum_succ', add_assoc]
    have h1 : ∀ i : Fin n, (i.castSucc).succ = (i.succ).castSucc := fun i => Fin.ext (by simp)
    have h2 : (Fin.last n).succ = Fin.last (n + 1) := Fin.ext (by simp)
    have h3 : (0 : Fin (n + 1)).castSucc = (0 : Fin (n + 2)) := Fin.ext (by simp)
    simp only [h1, h2, h3]

theorem sum_congr {n : Nat} {f g : Fin n → SuperOp K xs ys} (h : ∀ i, f i = g i) :
    sum n f = sum n g := by
  rw [show f = g from funext h]

@[simp] theorem sum_zero_fn (n : Nat) : sum n (fun _ => (zero : SuperOp K xs ys)) = zero := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sum_succ', ih, add_zero]

theorem sum_add (n : Nat) (f g : Fin n → SuperOp K xs ys) :
    sum n (fun i => f i + g i) = sum n f + sum n g := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [sum_succ', ih]
    rw [add_assoc, add_assoc]
    congr 1
    rw [← add_assoc, ← add_assoc]
    congr 1
    exact add_comm _ _

theorem sum_comp (n : Nat) (f : Fin n → SuperOp K ys zs) (A : SuperOp K xs ys) :
    sum n f ∘ₛ A = sum n (fun i => f i ∘ₛ A) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ', add_comp, ih]

theorem comp_sum (B : SuperOp K ys zs) (n : Nat) (f : Fin n → SuperOp K xs ys) :
    B ∘ₛ sum n f = sum n (fun i => B ∘ₛ f i) := by
  induction n with
  | zero => simp
  | succ n ih => simp only [sum_succ', comp_add, ih]

theorem sum_apply (n : Nat) (f : Fin n → SuperOp K xs ys) (ρ : Mat K xs xs) :
    (sum n f).apply ρ = Mat.msum n (fun i => (f i).apply ρ) := by
  induction n with
  | zero =>
    ext y x; simp [Mat.msum_apply]
  | succ n ih =>
    ext y x
    simp only [sum_succ', add_apply, ih, Mat.msum_apply, fsum_succ']
    rfl

theorem trace_sum (n : Nat) (f : Fin n → SuperOp K xs ys) (ρ : Mat K xs xs) :
    Mat.trace ((sum n f).apply ρ) = fsum n (fun i => Mat.trace ((f i).apply ρ)) := by
  rw [sum_apply]
  simp only [Mat.trace, Mat.msum_apply]
  unfold bsum
  exact lsum_comm (Basis.all ys) (finAll n) (fun y i => (f i).apply ρ y y)

/-- Iterated composition `D^r`. -/
def pow (D : SuperOp K xs xs) : Nat → SuperOp K xs xs
  | 0 => id xs
  | r + 1 => D ∘ₛ pow D r

@[simp] theorem pow_zero (D : SuperOp K xs xs) : D.pow 0 = id xs := rfl
@[simp] theorem pow_succ (D : SuperOp K xs xs) (r : Nat) : D.pow (r + 1) = D ∘ₛ D.pow r := rfl

theorem pow_succ_right (D : SuperOp K xs xs) (r : Nat) : D.pow (r + 1) = D.pow r ∘ₛ D := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [pow_succ]
    conv => lhs; rw [ih]
    rfl

theorem pow_add (D : SuperOp K xs xs) (m n : Nat) :
    D.pow (m + n) = D.pow m ∘ₛ D.pow n := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.succ_add, pow_succ, ih, ← comp_assoc]
    rfl

end Ring

section Star
variable {K : Type} [Scalar K] {xs ys : Ports}

/-- Conjugation superoperator `ρ ↦ U ⬝ ρ ⬝ U†`. -/
def adjoin (U : Mat K xs ys) : SuperOp K xs ys where
  apply ρ := U ⬝ ρ ⬝ U†
  map_add ρ σ := by rw [Mat.mul_add, Mat.add_mul]
  map_smul c ρ := by rw [Mat.mul_smul, Mat.smul_mul]

@[simp] theorem adjoin_apply (U : Mat K xs ys) (ρ : Mat K xs xs) :
    (adjoin U).apply ρ = U ⬝ ρ ⬝ U† := rfl

theorem adjoin_id : adjoin (Mat.id xs : Mat K xs xs) = id xs := by
  ext ρ y x; simp [Mat.adj_id]

theorem adjoin_comp {zs : Ports} (V : Mat K ys zs) (U : Mat K xs ys) :
    adjoin (V ⬝ U) = adjoin V ∘ₛ adjoin U := by
  ext ρ z₁ z₂
  simp only [adjoin_apply, comp_apply, Mat.adj_mul, Mat.mul_assoc]

theorem trace_adjoin_of_isometry {U : Mat K xs ys} (hU : U.Isometry) (ρ : Mat K xs xs) :
    Mat.trace ((adjoin U).apply ρ) = Mat.trace ρ := by
  rw [adjoin_apply, Mat.trace_mul_comm, ← Mat.mul_assoc, hU, Mat.id_mul]

end Star

end SuperOp

/-! ## Graded superoperators (formal power series in `u`) -/

/-- A `ℕ`-graded family of objects `A₀, A₁, A₂, …` representing `Σ_{k ≥ 0} u^k A_k`. -/
abbrev Graded (α : Type) := Nat → α

namespace Graded

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {xs ys zs ws : Ports}

open SuperOp

/-- The zero graded family. -/
def gZero : Graded (SuperOp K xs ys) := fun _ => SuperOp.zero

/-- Degree-0 constant embedding `F ↦ F · u⁰`. -/
def gConst (F : SuperOp K xs ys) : Graded (SuperOp K xs ys) :=
  fun k => if k = 0 then F else SuperOp.zero

/-- Multiplication by the formal cost variable `u`: `(u · A)_0 = 0`, `(u · A)_{k+1} = A_k`. -/
def gShift (A : Graded (SuperOp K xs ys)) : Graded (SuperOp K xs ys)
  | 0 => SuperOp.zero
  | k + 1 => A k

/-- Coefficientwise addition. -/
def gAdd (A B : Graded (SuperOp K xs ys)) : Graded (SuperOp K xs ys) :=
  fun k => A k + B k

/-- Graded Cauchy composition: `(A ∘_g B)_k = Σ_{i ≤ k} A_i ∘ₛ B_{k - i}`. -/
def gComp (A : Graded (SuperOp K ys zs)) (B : Graded (SuperOp K xs ys)) :
    Graded (SuperOp K xs zs) :=
  fun k => SuperOp.sum (k + 1) (fun i => A i.val ∘ₛ B (k - i.val))

@[simp] theorem gZero_apply (k : Nat) : (gZero : Graded (SuperOp K xs ys)) k = SuperOp.zero := rfl
@[simp] theorem gConst_zero (F : SuperOp K xs ys) : gConst F 0 = F := rfl
@[simp] theorem gConst_succ (F : SuperOp K xs ys) (k : Nat) : gConst F (k + 1) = SuperOp.zero := rfl
@[simp] theorem gShift_zero (A : Graded (SuperOp K xs ys)) : gShift A 0 = SuperOp.zero := rfl
@[simp] theorem gShift_succ (A : Graded (SuperOp K xs ys)) (k : Nat) : gShift A (k + 1) = A k := rfl
@[simp] theorem gAdd_apply (A B : Graded (SuperOp K xs ys)) (k : Nat) :
    gAdd A B k = A k + B k := rfl

theorem gComp_apply (A : Graded (SuperOp K ys zs)) (B : Graded (SuperOp K xs ys)) (k : Nat) :
    gComp A B k = SuperOp.sum (k + 1) (fun i => A i.val ∘ₛ B (k - i.val)) := rfl

/-- Triangular reindexing for finite double sums of superoperators. -/
private theorem sum_tri_realign (k : Nat) (f : Nat → Nat → Nat → SuperOp K xs ws) :
    SuperOp.sum (k + 1) (fun m =>
      SuperOp.sum (m.val + 1) (fun i => f i.val (m.val - i.val) (k - m.val))) =
    SuperOp.sum (k + 1) (fun i =>
      SuperOp.sum (k - i.val + 1) (fun j => f i.val j.val (k - i.val - j.val))) := by
  induction k generalizing f with
  | zero =>
    simp [SuperOp.sum_succ']
  | succ k ih =>
    rw [SuperOp.sum_succ']
    have lhs1 :
        SuperOp.sum (k + 1) (fun m =>
          SuperOp.sum (m.castSucc.val + 1)
            (fun i => f i.val (m.castSucc.val - i.val) (k + 1 - m.castSucc.val))) =
        SuperOp.sum (k + 1) (fun i =>
          SuperOp.sum (k - i.val + 1)
            (fun j => f i.val j.val (k - i.val - j.val + 1))) := by
      have hcongr :
          SuperOp.sum (k + 1) (fun m =>
            SuperOp.sum (m.castSucc.val + 1)
              (fun i => f i.val (m.castSucc.val - i.val) (k + 1 - m.castSucc.val))) =
          SuperOp.sum (k + 1) (fun m =>
            SuperOp.sum (m.val + 1)
              (fun i => f i.val (m.val - i.val) (k - m.val + 1))) := by
        refine SuperOp.sum_congr fun m => SuperOp.sum_congr fun i => ?_
        have hm : m.val ≤ k := Nat.le_of_lt_succ m.isLt
        simp only [Fin.val_castSucc, show k + 1 - m.val = k - m.val + 1 by omega]
      rw [hcongr]
      exact ih (fun i j l => f i j (l + 1))
    have lhs2 :
        SuperOp.sum ((Fin.last (k + 1)).val + 1)
          (fun i => f i.val ((Fin.last (k + 1)).val - i.val) (k + 1 - (Fin.last (k + 1)).val)) =
        SuperOp.sum (k + 1) (fun i => f i.val (k - i.val + 1) 0) + f (k + 1) 0 0 := by
      simp only [Fin.val_last, Nat.sub_self]
      rw [SuperOp.sum_succ']
      congr 1
      · refine SuperOp.sum_congr fun i => ?_
        have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
        simp [show k + 1 - i.val = k - i.val + 1 by omega]
      · simp
    rw [lhs1, lhs2]
    have rhs_split :
        SuperOp.sum (k + 2) (fun i =>
          SuperOp.sum (k + 1 - i.val + 1) (fun j => f i.val j.val (k + 1 - i.val - j.val))) =
        SuperOp.sum (k + 1) (fun i =>
          SuperOp.sum (k + 1 - i.val + 1)
            (fun j => f i.val j.val (k + 1 - i.val - j.val))) +
        f (k + 1) 0 0 := by
      rw [SuperOp.sum_succ']
      congr 1
      have hlast : (Fin.last (k + 1)).val = k + 1 := Fin.val_last _
      rw [hlast, Nat.sub_self, SuperOp.sum_succ', SuperOp.sum_zero_dim, SuperOp.zero_add]
      rfl
    rw [rhs_split]
    have step_left :
        SuperOp.sum (k + 1) (fun i =>
          SuperOp.sum (k - i.val + 1) (fun j => f i.val j.val (k - i.val - j.val + 1))) +
        SuperOp.sum (k + 1) (fun i => f i.val (k - i.val + 1) 0) =
        SuperOp.sum (k + 1) (fun i =>
          SuperOp.sum (k + 1 - i.val + 1) (fun j => f i.val j.val (k + 1 - i.val - j.val))) := by
      rw [← SuperOp.sum_add]
      refine SuperOp.sum_congr fun i => ?_
      have hi : i.val ≤ k := Nat.le_of_lt_succ i.isLt
      have hstep : k + 1 - i.val = k - i.val + 1 := by omega
      conv => rhs; rw [hstep, SuperOp.sum_succ']
      congr 1
      · refine SuperOp.sum_congr (K := K) (xs := xs) (ys := ws) (n := k - i.val + 1) fun j => ?_
        have hj : j.val ≤ k - i.val := Nat.le_of_lt_succ j.isLt
        have h1 : (j.castSucc).val = j.val := rfl
        have h2 : k - i.val + 1 - j.val = k - i.val - j.val + 1 := by omega
        rw [h1, h2]
      · simp
    rw [← step_left, SuperOp.add_assoc]

theorem gComp_assoc (C : Graded (SuperOp K zs ws)) (B : Graded (SuperOp K ys zs))
    (A : Graded (SuperOp K xs ys)) :
    gComp (gComp C B) A = gComp C (gComp B A) := by
  funext k
  simp only [gComp_apply, SuperOp.sum_comp, SuperOp.comp_sum, SuperOp.comp_assoc]
  exact sum_tri_realign k (fun i j l => C i ∘ₛ B j ∘ₛ A l)

theorem gComp_const_left (F : SuperOp K ys zs) (B : Graded (SuperOp K xs ys)) (k : Nat) :
    gComp (gConst F) B k = F ∘ₛ B k := by
  simp only [gComp_apply]
  rw [SuperOp.sum_succ]
  simp only [Fin.val_zero, gConst_zero, Nat.sub_zero]
  have rest : SuperOp.sum k (fun i => gConst F i.succ.val ∘ₛ B (k - i.succ.val)) =
      SuperOp.zero := by
    have : (fun i : Fin k => gConst F i.succ.val ∘ₛ B (k - i.succ.val)) =
        fun _ => SuperOp.zero := by
      funext i; simp [gConst]
    rw [this, SuperOp.sum_zero_fn]
  rw [rest, SuperOp.add_zero]

theorem gComp_const_right (A : Graded (SuperOp K ys zs)) (G : SuperOp K xs ys) (k : Nat) :
    gComp A (gConst G) k = A k ∘ₛ G := by
  simp only [gComp_apply]
  rw [SuperOp.sum_succ']
  simp only [Fin.val_last, Nat.sub_self, gConst_zero]
  have rest : SuperOp.sum k (fun i => A i.castSucc.val ∘ₛ gConst G (k - i.castSucc.val)) =
      SuperOp.zero := by
    have : (fun i : Fin k => A i.castSucc.val ∘ₛ gConst G (k - i.castSucc.val)) =
        fun _ => SuperOp.zero := by
      funext i
      have hi : k - i.castSucc.val ≠ 0 := by have := i.isLt; simp; omega
      by_cases h0 : k - i.castSucc.val = 0
      · exact absurd h0 hi
      · simp only [gConst, h0, ite_false, SuperOp.comp_zero]
    rw [this, SuperOp.sum_zero_fn]
  rw [rest, SuperOp.zero_add]

theorem gComp_add_left (A₁ A₂ : Graded (SuperOp K ys zs)) (B : Graded (SuperOp K xs ys)) :
    gComp (gAdd A₁ A₂) B = gAdd (gComp A₁ B) (gComp A₂ B) := by
  funext k
  simp only [gComp_apply, gAdd_apply, SuperOp.add_comp, SuperOp.sum_add]

theorem gComp_add_right (A : Graded (SuperOp K ys zs)) (B₁ B₂ : Graded (SuperOp K xs ys)) :
    gComp A (gAdd B₁ B₂) = gAdd (gComp A B₁) (gComp A B₂) := by
  funext k
  simp only [gComp_apply, gAdd_apply, SuperOp.comp_add, SuperOp.sum_add]

theorem gShift_comp_left (A : Graded (SuperOp K ys zs)) (B : Graded (SuperOp K xs ys)) :
    gComp (gShift A) B = gShift (gComp A B) := by
  funext k
  cases k with
  | zero => simp [gComp_apply, SuperOp.sum_succ']
  | succ k =>
    simp only [gComp_apply, gShift_succ]
    rw [SuperOp.sum_succ]
    simp only [Fin.val_zero, gShift_zero, SuperOp.zero_comp, SuperOp.zero_add]
    refine SuperOp.sum_congr fun i => ?_
    simp [gShift]

theorem gComp_shift_right (A : Graded (SuperOp K ys zs)) (B : Graded (SuperOp K xs ys)) :
    gComp A (gShift B) = gShift (gComp A B) := by
  funext k
  cases k with
  | zero => simp [gComp_apply, SuperOp.sum_succ']
  | succ k =>
    simp only [gComp_apply, gShift_succ]
    rw [SuperOp.sum_succ']
    simp only [Fin.val_last, Nat.sub_self, gShift_zero, SuperOp.comp_zero, SuperOp.add_zero]
    refine SuperOp.sum_congr fun i => ?_
    have hi : i.castSucc.val ≤ k := Nat.le_of_lt_succ i.isLt
    have e : k + 1 - i.castSucc.val = (k - i.castSucc.val) + 1 := by omega
    rw [e, gShift_succ]
    rfl

/-! ## The graded `while` fixpoint equation (`docs/manual.md` §5) -/

/-- Well-founded solution to `W(u) = u B(u) + u W(u) D(u)`:
`W₀ = 0`, `W_{k+1} = B_k + Σ_{i+j=k} W_i ∘ D_j`. -/
def whileLoop (B D : Graded (SuperOp K xs xs)) : (k : Nat) → SuperOp K xs xs
  | 0 => SuperOp.zero
  | k + 1 => B k + SuperOp.sum (k + 1) (fun i => whileLoop B D i.val ∘ₛ D (k - i.val))
termination_by k => k

@[simp] theorem whileLoop_zero (B D : Graded (SuperOp K xs xs)) :
    whileLoop B D 0 = SuperOp.zero := by
  rw [whileLoop]

theorem whileLoop_succ (B D : Graded (SuperOp K xs xs)) (k : Nat) :
    whileLoop B D (k + 1) =
      B k + SuperOp.sum (k + 1) (fun i => whileLoop B D i.val ∘ₛ D (k - i.val)) := by
  rw [whileLoop]

/-- `whileLoop B D` solves the graded fixpoint equation `W = u·B + u·(W ∘_g D)`. -/
theorem whileLoop_fixpoint (B D : Graded (SuperOp K xs xs)) :
    whileLoop B D = gAdd (gShift B) (gShift (gComp (whileLoop B D) D)) := by
  funext k
  cases k with
  | zero => simp
  | succ k => rw [whileLoop_succ, gAdd_apply, gShift_succ, gShift_succ, gComp_apply]

/-- Uniqueness of the solution to the graded fixpoint equation `W = u·B + u·(W ∘_g D)`. -/
theorem whileLoop_unique (B D W : Graded (SuperOp K xs xs))
    (hW : W = gAdd (gShift B) (gShift (gComp W D))) :
    W = whileLoop B D := by
  funext k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    cases k with
    | zero =>
      have h0 := congrFun hW 0
      simpa using h0
    | succ k =>
      have hk := congrFun hW (k + 1)
      simp only [gAdd_apply, gShift_succ, gComp_apply] at hk
      rw [hk, whileLoop_succ]
      congr 1
      refine SuperOp.sum_congr fun i => ?_
      rw [ih i.val i.isLt]

/-- Cumulative return through round `n`: `Return_{≤ n} = Σ_{k=0}^n W_k`. -/
def returnLe (B D : Graded (SuperOp K xs xs)) (n : Nat) : SuperOp K xs xs :=
  SuperOp.sum (n + 1) (fun k => whileLoop B D k.val)

@[simp] theorem returnLe_zero (B D : Graded (SuperOp K xs xs)) :
    returnLe B D 0 = SuperOp.zero := by
  simp [returnLe, SuperOp.sum_succ']

theorem returnLe_succ (B D : Graded (SuperOp K xs xs)) (n : Nat) :
    returnLe B D (n + 1) = returnLe B D n + whileLoop B D (n + 1) := by
  rfl

/-! ## Single-step (cost-1 body) specialization -/

/-- For a loop body of cost `0` (`B(u) = B₀`, `D(u) = D₀`), `W_{r+1} = B₀ ∘ₛ D₀^r`. -/
theorem whileLoop_const (B₀ D₀ : SuperOp K xs xs) (r : Nat) :
    whileLoop (gConst B₀) (gConst D₀) (r + 1) = B₀ ∘ₛ D₀.pow r := by
  induction r with
  | zero =>
    rw [whileLoop_succ, gConst_zero, SuperOp.sum_succ', SuperOp.sum_zero_dim,
      SuperOp.zero_add, Fin.val_last, whileLoop_zero, SuperOp.zero_comp,
      SuperOp.add_zero, SuperOp.pow_zero, SuperOp.comp_id]
  | succ r ih =>
    rw [whileLoop_succ, gConst_succ, SuperOp.zero_add]
    rw [SuperOp.sum_succ']
    have rest :
        SuperOp.sum (r + 1)
          (fun i => whileLoop (gConst B₀) (gConst D₀) i.castSucc.val ∘ₛ
            gConst D₀ (r + 1 - i.castSucc.val)) = SuperOp.zero := by
      have :
          (fun i : Fin (r + 1) =>
            whileLoop (gConst B₀) (gConst D₀) i.castSucc.val ∘ₛ
              gConst D₀ (r + 1 - i.castSucc.val)) = fun _ => SuperOp.zero := by
        funext i
        have hi : r + 1 - i.castSucc.val ≠ 0 := by have := i.isLt; simp; omega
        by_cases h0 : r + 1 - i.castSucc.val = 0
        · exact absurd h0 hi
        · simp only [gConst, h0, ite_false, SuperOp.comp_zero]
      rw [this, SuperOp.sum_zero_fn]
    rw [rest, SuperOp.zero_add]
    simp only [Fin.val_last, Nat.sub_self, gConst_zero]
    rw [ih, SuperOp.pow_succ_right, SuperOp.comp_assoc]

/-- Cumulative partial sum for a single-step loop: `Return_{≤ n+1} = Σ_{r=0}^n B₀ ∘ₛ D₀^r`. -/
theorem returnLe_const (B₀ D₀ : SuperOp K xs xs) (n : Nat) :
    returnLe (gConst B₀) (gConst D₀) (n + 1) =
      SuperOp.sum (n + 1) (fun r => B₀ ∘ₛ D₀.pow r.val) := by
  induction n with
  | zero =>
    rw [returnLe_succ, returnLe_zero, SuperOp.zero_add, whileLoop_const,
      SuperOp.sum_succ', SuperOp.sum_zero_dim, SuperOp.zero_add]
    rfl
  | succ n ih =>
    rw [returnLe_succ, ih, whileLoop_const, SuperOp.sum_succ']
    rfl

/-- Unfolding fixpoint identity at finite horizon: `Return_{≤ n+1} = B₀ + Return_{≤ n} ∘ₛ D₀`. -/
theorem returnLe_const_fixpoint (B₀ D₀ : SuperOp K xs xs) (n : Nat) :
    returnLe (gConst B₀) (gConst D₀) (n + 1) =
      B₀ + returnLe (gConst B₀) (gConst D₀) n ∘ₛ D₀ := by
  cases n with
  | zero =>
    rw [returnLe_const, returnLe_zero, SuperOp.zero_comp, SuperOp.add_zero]
    rw [SuperOp.sum_succ', SuperOp.sum_zero_dim, SuperOp.zero_add]
    simp [SuperOp.pow_zero]
  | succ n =>
    rw [returnLe_const, returnLe_const, SuperOp.sum_succ, SuperOp.sum_comp]
    congr 1
    · refine SuperOp.sum_congr fun i => ?_
      rw [Fin.val_succ, SuperOp.pow_succ_right]
      rfl

end Ring

end Graded

/-! ## Trace conservation and telescoping bounds (`docs/manual.md` §5) -/

section Telescoping
open scoped SuperOp
variable {K : Type} [Lean.Grind.CommRing K] {xs : Ports}

/-- **Exact telescoping identity** for a trace-preserving step `Tr(B(σ)) + Tr(D(σ)) = Tr(σ)`:
`Σ_{r < m} Tr((B ∘ D^r)(ρ)) + Tr(D^m(ρ)) = Tr(ρ)`. -/
theorem telescoping_eq (B D : SuperOp K xs xs)
    (hTP : ∀ σ : Mat K xs xs, Mat.trace (B.apply σ) + Mat.trace (D.apply σ) = Mat.trace σ)
    (m : Nat) (ρ : Mat K xs xs) :
    fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.val).apply ρ)) +
      Mat.trace ((D.pow m).apply ρ) = Mat.trace ρ := by
  induction m with
  | zero =>
    simp [SuperOp.pow]
  | succ m ih =>
    rw [fsum_succ']
    have hstep := hTP ((D.pow m).apply ρ)
    have hD : (D.pow (m + 1)).apply ρ = D.apply ((D.pow m).apply ρ) := rfl
    have hB : (B ∘ₛ D.pow m).apply ρ = B.apply ((D.pow m).apply ρ) := rfl
    rw [hD]
    change fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ)) +
      Mat.trace ((B ∘ₛ D.pow m).apply ρ) + Mat.trace (D.apply ((D.pow m).apply ρ)) = Mat.trace ρ
    rw [hB]
    have hassoc :
        fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ)) +
          Mat.trace (B.apply ((D.pow m).apply ρ)) + Mat.trace (D.apply ((D.pow m).apply ρ)) =
        fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ)) +
          (Mat.trace (B.apply ((D.pow m).apply ρ)) + Mat.trace (D.apply ((D.pow m).apply ρ))) := by
      grind
    rw [hassoc, hstep]
    exact ih

/-- Minimal preorder structure on scalars for trace-non-increasing bounds. -/
class TraceOrder (K : Type) [Lean.Grind.CommRing K] where
  le : K → K → Prop
  le_refl : ∀ a, le a a
  le_trans : ∀ {a b c}, le a b → le b c → le a c
  add_le_add_left : ∀ {a b} c, le a b → le (c + a) (c + b)

/-- **Telescoping trace-non-increasing bound**: if `Pos` is preserved by `D` and
`Tr(B(σ)) + Tr(D(σ)) ≤ Tr(σ)` for all `Pos σ`, then
`Σ_{r < m} Tr((B ∘ D^r)(ρ)) + Tr(D^m(ρ)) ≤ Tr(ρ)` for all `Pos ρ`. -/
theorem telescoping_le [TraceOrder K] (Pos : Mat K xs xs → Prop) (B D : SuperOp K xs xs)
    (hPos : ∀ σ, Pos σ → Pos (D.apply σ))
    (hTNI : ∀ σ, Pos σ →
      TraceOrder.le (Mat.trace (B.apply σ) + Mat.trace (D.apply σ)) (Mat.trace σ))
    (m : Nat) (ρ : Mat K xs xs) (hρ : Pos ρ) :
    TraceOrder.le
      (fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.val).apply ρ)) +
        Mat.trace ((D.pow m).apply ρ))
      (Mat.trace ρ) := by
  induction m with
  | zero =>
    simp only [fsum_zero_dim, K_zero_add, SuperOp.pow_zero, SuperOp.id_apply]
    exact TraceOrder.le_refl _
  | succ m ih =>
    have hpowPos : ∀ n, Pos ((D.pow n).apply ρ) := by
      intro n
      induction n with
      | zero => simpa using hρ
      | succ n ihn => exact hPos _ ihn
    have hstep := hTNI ((D.pow m).apply ρ) (hpowPos m)
    have hsum :
        fsum (m + 1) (fun r => Mat.trace ((B ∘ₛ D.pow r.val).apply ρ)) +
          Mat.trace ((D.pow (m + 1)).apply ρ) =
        fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ)) +
          (Mat.trace (B.apply ((D.pow m).apply ρ)) + Mat.trace (D.apply ((D.pow m).apply ρ))) := by
      rw [fsum_succ']
      change fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ)) +
        Mat.trace (B.apply ((D.pow m).apply ρ)) + Mat.trace (D.apply ((D.pow m).apply ρ)) = _
      grind
    rw [hsum]
    have h1 := TraceOrder.add_le_add_left
      (fsum m (fun r => Mat.trace ((B ∘ₛ D.pow r.castSucc.val).apply ρ))) hstep
    exact TraceOrder.le_trans h1 ih

end Telescoping

/-! ## `TraceOrder` instances for `ℚ` and `ℚ(ζ₈)` -/

instance : TraceOrder Rat where
  le a b := a ≤ b
  le_refl a := Rat.le_refl
  le_trans := Rat.le_trans
  add_le_add_left c hab := by grind

end While

namespace QOmega

private theorem rat_sq_nonneg (q : Rat) : 0 ≤ q * q := by
  rcases Rat.le_total (a := 0) (b := q) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -q := by grind
    have := Rat.mul_nonneg h' h'
    grind

private theorem rat_prod_le_of_sq_le {u v : Rat} (_hu : 0 ≤ u) (_hv : 0 ≤ v)
    (hsq : u * u ≤ v * v) : u ≤ v := by
  by_cases h : u ≤ v
  · exact h
  · exfalso
    have h1 : 0 < u - v := by grind
    have h2 : 0 < u + v := by grind
    have h3 : 0 < (u - v) * (u + v) := Rat.mul_pos h1 h2
    grind

private theorem qomega_mix_aux {A B C D : Rat}
    (hA : 0 ≤ A) (hB : 0 < B) (hD : 0 ≤ D)
    (hAB : 2 * (B * B) ≤ A * A) (hCD : C * C ≤ 2 * (D * D))
    (hAC : C ≤ A) (hDB : D ≤ B) :
    2 * ((B - D) * (B - D)) ≤ (A - C) * (A - C) := by
  have h1 := Rat.mul_nonneg (by grind : 0 ≤ A * A - 2 * (B * B)) (rat_sq_nonneg D)
  have h2 := Rat.mul_nonneg (rat_sq_nonneg B) (by grind : 0 ≤ 2 * (D * D) - C * C)
  have hAD : B * C ≤ A * D := by
    by_cases hC0 : 0 ≤ C
    · exact rat_prod_le_of_sq_le (Rat.mul_nonneg (Rat.le_of_lt hB) hC0)
        (Rat.mul_nonneg hA hD) (by grind)
    · have := Rat.mul_nonneg hA hD
      have hBC : B * C ≤ 0 := by
        have := Rat.mul_nonneg (Rat.le_of_lt hB) (by grind : 0 ≤ -C)
        grind
      grind
  have hBA : A * (B - D) ≤ B * (A - C) := by grind
  have hsq1 : (A * (B - D)) * (A * (B - D)) ≤ (B * (A - C)) * (B * (A - C)) := by
    have hn1 : 0 ≤ A * (B - D) := Rat.mul_nonneg hA (by grind)
    have hn2 : 0 ≤ B * (A - C) := Rat.mul_nonneg (Rat.le_of_lt hB) (by grind)
    have := Rat.mul_nonneg (by grind : 0 ≤ B * (A - C) - A * (B - D))
      (by grind : 0 ≤ B * (A - C) + A * (B - D))
    grind
  have hsq2 : 2 * ((B * (B - D)) * (B * (B - D))) ≤ (A * (B - D)) * (A * (B - D)) := by
    have := Rat.mul_nonneg (by grind : 0 ≤ A * A - 2 * (B * B)) (rat_sq_nonneg (B - D))
    grind
  have hB2 : 0 < B * B := Rat.mul_pos hB hB
  by_cases hgood : 2 * ((B - D) * (B - D)) ≤ (A - C) * (A - C)
  · exact hgood
  · exfalso
    have hneg : 0 < (B * B) * (2 * ((B - D) * (B - D)) - (A - C) * (A - C)) :=
      Rat.mul_pos hB2 (by grind)
    grind

/-- `Nonneg` on `ℚ(ζ₈)` (i.e. `a + b√2 ≥ 0`) is closed under addition. -/
theorem nonneg_add {x y : QOmega} (hx : x.Nonneg) (hy : y.Nonneg) : (x + y).Nonneg := by
  rcases hx with ⟨⟨hxc, hxd⟩, hxcond⟩
  rcases hy with ⟨⟨hyc, hyd⟩, hycond⟩
  refine ⟨⟨by simp [hxc, hyc], by simp [hxd, hyd]; grind⟩, ?_⟩
  simp only [add_a, add_b]
  by_cases ha : 0 ≤ x.a + y.a <;> by_cases hb : 0 ≤ x.b + y.b
  · exact Or.inl ⟨ha, hb⟩
  · refine Or.inr (Or.inl ⟨ha, ?_⟩)
    rcases hxcond with ⟨hxa, hxb⟩ | ⟨hxa, hxsq⟩ | ⟨hxb, hxsq⟩ <;>
      rcases hycond with ⟨hya, hyb⟩ | ⟨hya, hysq⟩ | ⟨hyb, hysq⟩
    · exfalso; grind
    · have hb5 : (-(x.b + y.b)) * (-(x.b + y.b)) ≤ (-y.b) * (-y.b) := by
        have := Rat.mul_nonneg (by grind : 0 ≤ (-y.b) - (-(x.b + y.b)))
          (by grind : 0 ≤ (-y.b) + (-(x.b + y.b)))
        grind
      have ha5 : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) := by
        have := Rat.mul_nonneg hxa (by grind : 0 ≤ x.a + 2 * y.a)
        grind
      grind
    · exfalso; grind
    · have hb5 : (-(x.b + y.b)) * (-(x.b + y.b)) ≤ (-x.b) * (-x.b) := by
        have := Rat.mul_nonneg (by grind : 0 ≤ (-x.b) - (-(x.b + y.b)))
          (by grind : 0 ≤ (-x.b) + (-(x.b + y.b)))
        grind
      have ha5 : x.a * x.a ≤ (x.a + y.a) * (x.a + y.a) := by
        have := Rat.mul_nonneg hya (by grind : 0 ≤ y.a + 2 * x.a)
        grind
      grind
    · have hxy : 2 * (x.b * y.b) ≤ x.a * y.a := by
        by_cases hneg : 2 * (x.b * y.b) ≤ 0
        · have := Rat.mul_nonneg hxa hya; grind
        · have h1 := Rat.mul_nonneg (by grind : 0 ≤ x.a * x.a - 2 * (x.b * x.b)) (rat_sq_nonneg y.b)
          have h2 := Rat.mul_nonneg (rat_sq_nonneg x.a) (by grind : 0 ≤ y.a * y.a - 2 * (y.b * y.b))
          exact rat_prod_le_of_sq_le (by grind) (Rat.mul_nonneg hxa hya) (by grind)
      grind
    · by_cases hya0 : 0 ≤ y.a
      · have hb5 : (-(x.b + y.b)) * (-(x.b + y.b)) ≤ (-x.b) * (-x.b) := by
          have := Rat.mul_nonneg (by grind : 0 ≤ (-x.b) - (-(x.b + y.b)))
            (by grind : 0 ≤ (-x.b) + (-(x.b + y.b)))
          grind
        have ha5 : x.a * x.a ≤ (x.a + y.a) * (x.a + y.a) := by
          have := Rat.mul_nonneg hya0 (by grind : 0 ≤ y.a + 2 * x.a)
          grind
        grind
      · have h := qomega_mix_aux (A := x.a) (B := -x.b) (C := -y.a) (D := y.b)
          hxa (by grind) hyb (by grind) (by grind) (by grind) (by grind)
        grind
    · exfalso; grind
    · by_cases hxa0 : 0 ≤ x.a
      · have hb5 : (-(x.b + y.b)) * (-(x.b + y.b)) ≤ (-y.b) * (-y.b) := by
          have := Rat.mul_nonneg (by grind : 0 ≤ (-y.b) - (-(x.b + y.b)))
            (by grind : 0 ≤ (-y.b) + (-(x.b + y.b)))
          grind
        have ha5 : y.a * y.a ≤ (x.a + y.a) * (x.a + y.a) := by
          have := Rat.mul_nonneg hxa0 (by grind : 0 ≤ x.a + 2 * y.a)
          grind
        grind
      · have h := qomega_mix_aux (A := y.a) (B := -y.b) (C := -x.a) (D := x.b)
          hya (by grind) hxb (by grind) (by grind) (by grind) (by grind)
        grind
    · exfalso; grind
  · refine Or.inr (Or.inr ⟨hb, ?_⟩)
    rcases hxcond with ⟨hxa, hxb⟩ | ⟨hxa, hxsq⟩ | ⟨hxb, hxsq⟩ <;>
      rcases hycond with ⟨hya, hyb⟩ | ⟨hya, hysq⟩ | ⟨hyb, hysq⟩
    · exfalso; grind
    · exfalso; grind
    · have ha5 : (-(x.a + y.a)) * (-(x.a + y.a)) ≤ (-y.a) * (-y.a) := by
        have := Rat.mul_nonneg (by grind : 0 ≤ (-y.a) - (-(x.a + y.a)))
          (by grind : 0 ≤ (-y.a) + (-(x.a + y.a)))
        grind
      have hb5 : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) := by
        have := Rat.mul_nonneg hxb (by grind : 0 ≤ x.b + 2 * y.b)
        grind
      grind
    · exfalso; grind
    · exfalso; grind
    · by_cases hxb0 : 0 ≤ x.b
      · have ha5 : (-(x.a + y.a)) * (-(x.a + y.a)) ≤ (-y.a) * (-y.a) := by
          have := Rat.mul_nonneg (by grind : 0 ≤ (-y.a) - (-(x.a + y.a)))
            (by grind : 0 ≤ (-y.a) + (-(x.a + y.a)))
          grind
        have hb5 : y.b * y.b ≤ (x.b + y.b) * (x.b + y.b) := by
          have := Rat.mul_nonneg hxb0 (by grind : 0 ≤ x.b + 2 * y.b)
          grind
        grind
      · have h := qomega_mix_aux (A := 2 * y.b) (B := -y.a) (C := -2 * x.b) (D := x.a)
          (by grind) (by grind) hxa (by grind) (by grind) (by grind) (by grind)
        grind
    · have ha5 : (-(x.a + y.a)) * (-(x.a + y.a)) ≤ (-x.a) * (-x.a) := by
        have := Rat.mul_nonneg (by grind : 0 ≤ (-x.a) - (-(x.a + y.a)))
          (by grind : 0 ≤ (-x.a) + (-(x.a + y.a)))
        grind
      have hb5 : x.b * x.b ≤ (x.b + y.b) * (x.b + y.b) := by
        have := Rat.mul_nonneg hyb (by grind : 0 ≤ y.b + 2 * x.b)
        grind
      grind
    · by_cases hyb0 : 0 ≤ y.b
      · have ha5 : (-(x.a + y.a)) * (-(x.a + y.a)) ≤ (-x.a) * (-x.a) := by
          have := Rat.mul_nonneg (by grind : 0 ≤ (-x.a) - (-(x.a + y.a)))
            (by grind : 0 ≤ (-x.a) + (-(x.a + y.a)))
          grind
        have hb5 : x.b * x.b ≤ (x.b + y.b) * (x.b + y.b) := by
          have := Rat.mul_nonneg hyb0 (by grind : 0 ≤ y.b + 2 * x.b)
          grind
        grind
      · have h := qomega_mix_aux (A := 2 * x.b) (B := -x.a) (C := -2 * y.b) (D := y.a)
          (by grind) (by grind) hya (by grind) (by grind) (by grind) (by grind)
        grind
    · have hxy : x.a * y.a ≤ 2 * (x.b * y.b) := by
        by_cases hneg : x.a * y.a ≤ 0
        · have := Rat.mul_nonneg hxb hyb; grind
        · have h1 := Rat.mul_nonneg (by grind : 0 ≤ 2 * (x.b * x.b) - x.a * x.a) (rat_sq_nonneg y.a)
          have h2 := Rat.mul_nonneg (rat_sq_nonneg x.b) (by grind : 0 ≤ 2 * (y.b * y.b) - y.a * y.a)
          have h3 : 0 ≤ x.a * y.a := by grind
          have h4 : 0 ≤ 2 * (x.b * y.b) := by have := Rat.mul_nonneg hxb hyb; grind
          exact rat_prod_le_of_sq_le h3 h4 (by grind)
      grind
  · exfalso
    rcases hxcond with ⟨hxa, hxb⟩ | ⟨hxa, hxsq⟩ | ⟨hxb, hxsq⟩ <;>
      rcases hycond with ⟨hya, hyb⟩ | ⟨hya, hysq⟩ | ⟨hyb, hysq⟩
    · grind
    · grind
    · have h1 : x.a * x.a < y.a * y.a := by
        have := Rat.mul_pos (by grind : 0 < (-y.a) - x.a) (by grind : 0 < (-y.a) + x.a)
        grind
      have h2 : y.b * y.b < x.b * x.b := by
        have := Rat.mul_pos (by grind : 0 < (-x.b) - y.b) (by grind : 0 < (-x.b) + y.b)
        grind
      grind
    · grind
    · grind
    · have h1 : x.a * x.a < y.a * y.a := by
        have := Rat.mul_pos (by grind : 0 < (-y.a) - x.a) (by grind : 0 < (-y.a) + x.a)
        grind
      have h2 : y.b * y.b < x.b * x.b := by
        have := Rat.mul_pos (by grind : 0 < (-x.b) - y.b) (by grind : 0 < (-x.b) + y.b)
        grind
      grind
    · have h1 : y.a * y.a < x.a * x.a := by
        have := Rat.mul_pos (by grind : 0 < (-x.a) - y.a) (by grind : 0 < (-x.a) + y.a)
        grind
      have h2 : x.b * x.b < y.b * y.b := by
        have := Rat.mul_pos (by grind : 0 < (-y.b) - x.b) (by grind : 0 < (-y.b) + x.b)
        grind
      grind
    · have h1 : y.a * y.a < x.a * x.a := by
        have := Rat.mul_pos (by grind : 0 < (-x.a) - y.a) (by grind : 0 < (-x.a) + y.a)
        grind
      have h2 : x.b * x.b < y.b * y.b := by
        have := Rat.mul_pos (by grind : 0 < (-y.b) - x.b) (by grind : 0 < (-y.b) + x.b)
        grind
      grind
    · grind

theorem nonneg_zero : (0 : QOmega).Nonneg := by
  refine ⟨⟨rfl, rfl⟩, Or.inl ⟨Rat.le_refl, Rat.le_refl⟩⟩

instance : While.TraceOrder QOmega where
  le a b := (b - a).Nonneg
  le_refl a := by
    have : a - a = 0 := by qo
    rw [this]
    exact nonneg_zero
  le_trans {a b c} hab hbc := by
    have : c - a = (c - b) + (b - a) := by qo
    rw [this]
    exact nonneg_add hbc hab
  add_le_add_left {a b} c hab := by
    have : (c + b) - (c + a) = b - a := by qo
    rw [this]
    exact hab

end QOmega

end Qif
