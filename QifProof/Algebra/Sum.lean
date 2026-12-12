import Qif.Algebra.Scalar

/-!
# Finite sums over lists, and over `Fin n`

`lsum l f = Σ_{a ∈ l} f a` in any `Lean.Grind.CommRing`.  Every sum in the linear-algebra layer is
an `lsum`, so a single set of lemmas (linearity, Fubini, exchange, Kronecker delta) serves all of
them.  `Mathlib` is not used; ring identities are discharged by `grind`.
-/

namespace Qif

section Ring
variable {K : Type} [Lean.Grind.CommRing K]

/-! ### Generic ring simp lemmas (the `Lean.Grind` classes are not simp-normalised by default) -/

@[simp] theorem K_add_zero (a : K) : a + 0 = a := Lean.Grind.Semiring.add_zero a
@[simp] theorem K_zero_add (a : K) : 0 + a = a := by grind
@[simp] theorem K_mul_one (a : K) : a * 1 = a := Lean.Grind.Semiring.mul_one a
@[simp] theorem K_one_mul (a : K) : 1 * a = a := Lean.Grind.Semiring.one_mul a
@[simp] theorem K_mul_zero (a : K) : a * 0 = 0 := Lean.Grind.Semiring.mul_zero a
@[simp] theorem K_zero_mul (a : K) : 0 * a = 0 := Lean.Grind.Semiring.zero_mul a
@[simp] theorem K_neg_zero : -(0 : K) = 0 := by grind
@[simp] theorem K_neg_neg (a : K) : - -a = a := by grind
@[simp] theorem K_neg_mul_neg (a b : K) : -a * -b = a * b := by grind

@[simp] theorem K_mul_ite (p : Prop) [Decidable p] (a b c : K) :
    a * (if p then b else c) = if p then a * b else a * c := by
  split <;> rfl
@[simp] theorem K_ite_mul (p : Prop) [Decidable p] (a b c : K) :
    (if p then a else b) * c = if p then a * c else b * c := by
  split <;> rfl

end Ring

section LSum
variable {K : Type} [Lean.Grind.CommRing K] {α β : Type}

/-- `Σ_{a ∈ l} f a`. -/
def lsum (l : List α) (f : α → K) : K := l.foldr (fun a s => f a + s) 0

@[simp] theorem lsum_nil (f : α → K) : lsum [] f = 0 := rfl
@[simp] theorem lsum_cons (a : α) (l : List α) (f : α → K) :
    lsum (a :: l) f = f a + lsum l f := rfl

theorem lsum_append (l₁ l₂ : List α) (f : α → K) :
    lsum (l₁ ++ l₂) f = lsum l₁ f + lsum l₂ f := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [List.cons_append, lsum_cons, ih]; grind

@[simp] theorem lsum_map (l : List β) (g : β → α) (f : α → K) :
    lsum (l.map g) f = lsum l (fun b => f (g b)) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem lsum_flatMap (l : List β) (g : β → List α) (f : α → K) :
    lsum (l.flatMap g) f = lsum l (fun b => lsum (g b) f) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, lsum_append, ih]

theorem lsum_congr {l : List α} {f g : α → K} (h : ∀ a ∈ l, f a = g a) :
    lsum l f = lsum l g := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [lsum_cons]
    rw [h a (List.mem_cons_self), ih (fun b hb => h b (List.mem_cons_of_mem a hb))]

@[simp] theorem lsum_zero (l : List α) : lsum l (fun _ => (0 : K)) = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [ih]

theorem lsum_add (l : List α) (f g : α → K) :
    lsum l (fun a => f a + g a) = lsum l f + lsum l g := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_neg (l : List α) (f : α → K) : lsum l (fun a => -f a) = -lsum l f := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; grind

theorem lsum_mul_left (c : K) (l : List α) (f : α → K) :
    c * lsum l f = lsum l (fun a => c * f a) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ← ih]; grind

theorem lsum_mul_right (c : K) (l : List α) (f : α → K) :
    lsum l f * c = lsum l (fun a => f a * c) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ← ih]; grind

/-- Exchange of summation order (Fubini for finite lists). -/
theorem lsum_comm (l₁ : List α) (l₂ : List β) (f : α → β → K) :
    lsum l₁ (fun a => lsum l₂ (fun b => f a b)) = lsum l₂ (fun b => lsum l₁ (fun a => f a b)) := by
  induction l₁ with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, ih]; rw [← lsum_add]

theorem lsum_mul_lsum (l₁ : List α) (l₂ : List β) (f : α → K) (g : β → K) :
    lsum l₁ f * lsum l₂ g = lsum l₁ (fun a => lsum l₂ (fun b => f a * g b)) := by
  rw [lsum_mul_right]
  exact lsum_congr fun a _ => lsum_mul_left _ _ _

theorem lsum_star {K : Type} [Scalar K] (l : List α) (f : α → K) :
    star (lsum l f) = lsum l (fun a => star (f a)) := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [lsum_cons, star_add', ih]

end LSum

/-! ### Sums over `Fin n` -/

/-- All elements of `Fin n`, in increasing order. -/
def finAll : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 => 0 :: (finAll n).map Fin.succ

theorem mem_finAll : ∀ {n : Nat} (i : Fin n), i ∈ finAll n
  | 0, i => i.elim0
  | n + 1, i => by
    refine Fin.cases ?_ (fun j => ?_) i
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_map_of_mem (mem_finAll j))

section FSum
variable {K : Type} [Lean.Grind.CommRing K]

/-- `Σ_{i < n} f i`. -/
def fsum (n : Nat) (f : Fin n → K) : K := lsum (finAll n) f

@[simp] theorem fsum_zero_dim (f : Fin 0 → K) : fsum 0 f = 0 := rfl

theorem fsum_succ (n : Nat) (f : Fin (n + 1) → K) :
    fsum (n + 1) f = f 0 + fsum n (fun i => f i.succ) := by
  simp [fsum, finAll]

/-- Kronecker delta. -/
@[simp] theorem fsum_ite_eq (n : Nat) (j : Fin n) (f : Fin n → K) :
    fsum n (fun i => if i = j then f i else 0) = f j := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [fsum_succ]
    refine Fin.cases ?_ (fun j' => ?_) j
    · simp only [ite_true, Fin.succ_ne_zero, ite_false]
      simp [fsum, lsum_zero]
    · simp only [Fin.succ_inj, (Fin.succ_ne_zero j').symm, ite_false, K_zero_add]
      exact ih j' (fun i => f i.succ)

@[simp] theorem fsum_ite_eq' (n : Nat) (j : Fin n) (f : Fin n → K) :
    fsum n (fun i => if j = i then f i else 0) = f j := by
  have : (fun i => if j = i then f i else 0) = (fun i => if i = j then f i else 0) := by
    funext i; by_cases h : i = j
    · simp [h]
    · have h' : ¬ j = i := fun e => h e.symm
      simp [h, h']
  rw [this, fsum_ite_eq]

theorem fsum_congr {n : Nat} {f g : Fin n → K} (h : ∀ i, f i = g i) : fsum n f = fsum n g := by
  rw [show f = g from funext h]

theorem fsum_mul_right (n : Nat) (f : Fin n → K) (c : K) :
    fsum n f * c = fsum n (fun i => f i * c) := lsum_mul_right _ _ _

theorem fsum_ite_const (n : Nat) (p : Prop) [Decidable p] (f : Fin n → K) :
    fsum n (fun i => if p then f i else 0) = if p then fsum n f else 0 := by
  by_cases h : p <;> simp [h, fsum, lsum_zero]

theorem fsum_succ' (k : Nat) (f : Fin (k + 1) → K) :
    fsum (k + 1) f = fsum k (fun i => f i.castSucc) + f (Fin.last k) := by
  induction k with
  | zero =>
    rw [fsum_succ]
    simp only [fsum_zero_dim, K_add_zero, K_zero_add]
    rfl
  | succ k ih =>
    rw [fsum_succ, ih (fun i => f i.succ), fsum_succ]
    have h1 : ∀ i : Fin k, (i.castSucc).succ = (i.succ).castSucc := fun i => Fin.ext (by simp)
    have h2 : (Fin.last k).succ = Fin.last (k + 1) := Fin.ext (by simp)
    have h3 : (0 : Fin (k + 1)).castSucc = (0 : Fin (k + 2)) := Fin.ext (by simp)
    simp only [h1, h2, h3]
    grind

/-- Splitting a sum over `Fin (m + n)` into its first `m` and last `n` terms. -/
theorem fsum_add_split (m n : Nat) (f : Fin (m + n) → K) :
    fsum (m + n) f =
      fsum m (fun i => f (Fin.castAdd n i)) + fsum n (fun j => f (Fin.natAdd m j)) := by
  induction n with
  | zero =>
    simp only [fsum_zero_dim, K_add_zero]
    rfl
  | succ n ih =>
    refine (fsum_succ' (m + n) f).trans ?_
    rw [ih (fun i => f i.castSucc), fsum_succ']
    have h1 : ∀ i : Fin m, (Fin.castAdd n i).castSucc = Fin.castAdd (n + 1) i :=
      fun i => Fin.ext (by simp)
    have h2 : ∀ j : Fin n, (Fin.natAdd m j).castSucc = Fin.natAdd m j.castSucc :=
      fun j => Fin.ext (by simp)
    have h3 : Fin.last (m + n) = Fin.natAdd m (Fin.last n) := Fin.ext (by simp)
    simp only [h1, h2, h3]
    grind

@[simp] theorem fsum_zero (n : Nat) : fsum n (fun _ => (0 : K)) = 0 := lsum_zero _

end FSum

end Qif
