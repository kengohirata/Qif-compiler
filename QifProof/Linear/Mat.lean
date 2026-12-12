import QifProof.Linear.Basis

/-!
# Exact finite-dimensional matrices

`Mat K xs ys` is a linear map from the wires `xs` to the wires `ys`, i.e. a matrix with rows
indexed by `Basis ys` (outputs) and columns by `Basis xs` (inputs).  All definitions are
computable, so concrete instances over `QOmega` can be checked by `decide +kernel`; all laws are
proved for an arbitrary `Scalar K`.  See `docs/architecture-plan.md` §4.3.
-/

namespace Qif

/-- Matrices from wires `xs` to wires `ys`: `A y x = ⟨y|A|x⟩`. -/
def Mat (K : Type) (xs ys : Ports) : Type := Basis ys → Basis xs → K

/-- Column vectors (states) on the wires `xs`. -/
abbrev Vec (K : Type) (xs : Ports) := Mat K [] xs

namespace Mat

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {xs ys zs ws us vs : Ports}

omit [Lean.Grind.CommRing K] in
@[ext] theorem ext {A B : Mat K xs ys} (h : ∀ y x, A y x = B y x) : A = B :=
  funext fun y => funext fun x => h y x

omit [Lean.Grind.CommRing K] in
/-- Entrywise decision procedure; `decide +kernel` uses it for concrete matrices. -/
def decEqMat [DecidableEq K] (A B : Mat K xs ys) : Decidable (A = B) :=
  have : ∀ y, Decidable (∀ x, A y x = B y x) := fun _ => Basis.decForall _
  have : Decidable (∀ y x, A y x = B y x) := Basis.decForall _
  decidable_of_iff (∀ y x, A y x = B y x) ⟨ext, fun h _ _ => h ▸ rfl⟩

instance [DecidableEq K] : DecidableEq (Mat K xs ys) := decEqMat

/-! ### Basic operations -/

/-- Matrix product `B ⬝ A` (first `A`, then `B`). -/
def mul (B : Mat K ys zs) (A : Mat K xs ys) : Mat K xs zs :=
  fun z x => bsum ys (fun y => B z y * A y x)

/-- Identity matrix. -/
def id (xs : Ports) : Mat K xs xs := fun y x => if y = x then 1 else 0

/-- Zero matrix. -/
def zero : Mat K xs ys := fun _ _ => 0

/-- Entrywise sum. -/
def add (A B : Mat K xs ys) : Mat K xs ys := fun y x => A y x + B y x

/-- Scalar multiple. -/
def smul (c : K) (A : Mat K xs ys) : Mat K xs ys := fun y x => c * A y x

/-- `Σ_{i < n} f i`. -/
def msum (n : Nat) (f : Fin n → Mat K xs ys) : Mat K xs ys := fun y x => fsum n (fun i => f i y x)

/-- Kronecker (tensor) product. -/
def kron (A : Mat K xs ys) (B : Mat K us vs) : Mat K (xs ++ us) (ys ++ vs) :=
  fun y x => A (Basis.split y).1 (Basis.split x).1 * B (Basis.split y).2 (Basis.split x).2

/-- Monomial matrix `|x⟩ ↦ φ(x) |σ x⟩` (a permutation with phases when `σ` is bijective). -/
def monomial (σ : Basis xs → Basis ys) (φ : Basis xs → K) : Mat K xs ys :=
  fun y x => if σ x = y then φ x else 0

/-- The (partial) permutation matrix of a function on basis states: `|x⟩ ↦ |σ x⟩`. -/
def ofFun (σ : Basis xs → Basis ys) : Mat K xs ys := monomial σ (fun _ => 1)

/-- Diagonal matrix. -/
def diag (φ : Basis xs → K) : Mat K xs xs := monomial (fun x => x) φ

/-- The basis column vector `|b⟩`. -/
def ket (b : Basis xs) : Vec K xs := fun y _ => if y = b then 1 else 0

/-- The `(i, j)` block of `U` along a leading wire `w` (`i` = output, `j` = input):
`U_{ij} = (⟨i| ⊗ I) U (|j⟩ ⊗ I)`. -/
def blk {w : Nat} (U : Mat K (w :: xs) (w :: ys)) (i j : Fin w) : Mat K xs ys :=
  fun y x => U (i, y) (j, x)

/-- Partial trace over the leading wire: `Σᵢ U_{ii}` (the `F` of tex Lemma 1). -/
def ptrace1 {w : Nat} (U : Mat K (w :: xs) (w :: ys)) : Mat K xs ys := msum w (fun i => blk U i i)

/-- Trace. -/
def trace (A : Mat K xs xs) : K := bsum xs (fun x => A x x)

/-- Partial trace over the trailing block `zs`. -/
def ptraceR (ys zs : Ports) (A : Mat K (ys ++ zs) (ys ++ zs)) : Mat K ys ys :=
  fun y y' => bsum zs (fun z => A (Basis.append y z) (Basis.append y' z))

/-- Partial trace over the leading block `ys`. -/
def ptraceL (ys zs : Ports) (A : Mat K (ys ++ zs) (ys ++ zs)) : Mat K zs zs :=
  fun z z' => bsum ys (fun y => A (Basis.append y z) (Basis.append y z'))

/-- Indicator of the control value `b` on one qubit. -/
def ind (b : Fin 2) (x : Basis [2]) : K := if x.1 = b then 1 else 0

/-- The projector `|b⟩⟨b|` on one qubit. -/
def proj (b : Fin 2) : Mat K [2] [2] := diag (ind b)

/-- Coherent control with the control **last**: `A ⊗ |0⟩⟨0| + B ⊗ |1⟩⟨1|` (tex eq. 2). -/
def mux (A B : Mat K xs ys) : Mat K (xs ++ [2]) (ys ++ [2]) :=
  add (kron A (proj 0)) (kron B (proj 1))

/-- Transport along port equalities. -/
def castPorts {xs xs' ys ys' : Ports} (h₁ : xs = xs') (h₂ : ys = ys') (A : Mat K xs ys) :
    Mat K xs' ys' :=
  match h₁, h₂ with
  | rfl, rfl => A

/-- Matrix from explicit rows, indexed by big-endian flat indices (for concrete tests). -/
def ofRows (xs ys : Ports) (rows : List (List K)) : Mat K xs ys :=
  fun y x => (rows.getD (Basis.flat y) []).getD (Basis.flat x) 0

instance : Add (Mat K xs ys) := ⟨add⟩

/-- Matrix product: `B ⬝ A` applies `A` first. -/
scoped infixl:75 " ⬝ " => Mat.mul
/-- Kronecker product. -/
scoped infixl:70 " ⊗ₖ " => Mat.kron
/-- Scalar multiple. -/
scoped infixr:73 " •ₘ " => Mat.smul

/-! ### Entry lemmas -/

theorem mul_apply (B : Mat K ys zs) (A : Mat K xs ys) (z : Basis zs) (x : Basis xs) :
    (B ⬝ A) z x = bsum ys (fun y => B z y * A y x) := rfl
theorem id_apply (y x : Basis xs) : (id xs : Mat K xs xs) y x = if y = x then 1 else 0 := rfl
@[simp] theorem zero_apply (y : Basis ys) (x : Basis xs) : (zero : Mat K xs ys) y x = 0 := rfl
@[simp] theorem add_apply (A B : Mat K xs ys) (y x) : (A + B) y x = A y x + B y x := rfl
@[simp] theorem add_apply' (A B : Mat K xs ys) (y x) : (add A B) y x = A y x + B y x := rfl
@[simp] theorem smul_apply (c : K) (A : Mat K xs ys) (y x) : (c •ₘ A) y x = c * A y x := rfl
@[simp] theorem msum_apply (n : Nat) (f : Fin n → Mat K xs ys) (y x) :
    msum n f y x = fsum n (fun i => f i y x) := rfl
theorem kron_apply (A : Mat K xs ys) (B : Mat K us vs) (y x) :
    (A ⊗ₖ B) y x =
      A (Basis.split y).1 (Basis.split x).1 * B (Basis.split y).2 (Basis.split x).2 := rfl
@[simp] theorem kron_apply_append (A : Mat K xs ys) (B : Mat K us vs) (y₁ y₂ x₁ x₂) :
    (A ⊗ₖ B) (Basis.append y₁ y₂) (Basis.append x₁ x₂) = A y₁ x₁ * B y₂ x₂ := by
  simp [kron_apply]
@[simp] theorem monomial_apply (σ : Basis xs → Basis ys) (φ : Basis xs → K) (y x) :
    monomial σ φ y x = if σ x = y then φ x else 0 := rfl
@[simp] theorem ofFun_apply (σ : Basis xs → Basis ys) (y x) :
    (ofFun σ : Mat K xs ys) y x = if σ x = y then 1 else 0 := rfl
@[simp] theorem diag_apply (φ : Basis xs → K) (y x) :
    diag φ y x = if x = y then φ x else 0 := rfl
@[simp] theorem ket_apply (b y : Basis xs) (u : Basis []) :
    (ket b : Vec K xs) y u = if y = b then 1 else 0 := rfl
omit [Lean.Grind.CommRing K] in
@[simp] theorem blk_apply {w : Nat} (U : Mat K (w :: xs) (w :: ys)) (i j y x) :
    blk U i j y x = U (i, y) (j, x) := rfl

/-! ### Algebra of products -/

theorem mul_assoc (C : Mat K zs ws) (B : Mat K ys zs) (A : Mat K xs ys) :
    (C ⬝ B) ⬝ A = C ⬝ (B ⬝ A) := by
  ext w x
  simp only [mul_apply, bsum_mul_right, bsum_mul_left]
  rw [bsum_comm]
  apply bsum_congr; intro z; apply bsum_congr; intro y; grind

@[simp] theorem id_mul (A : Mat K xs ys) : id ys ⬝ A = A := by
  ext y x; simp [mul_apply, id_apply]

@[simp] theorem mul_id (A : Mat K xs ys) : A ⬝ id xs = A := by
  ext y x; simp [mul_apply, id_apply]

@[simp] theorem zero_mul (A : Mat K xs ys) : (zero : Mat K ys zs) ⬝ A = zero := by
  ext z x; simp [mul_apply]

@[simp] theorem mul_zero (B : Mat K ys zs) : B ⬝ (zero : Mat K xs ys) = zero := by
  ext z x; simp [mul_apply]

theorem mul_add (C : Mat K ys zs) (A B : Mat K xs ys) : C ⬝ (A + B) = C ⬝ A + C ⬝ B := by
  ext z x; simp only [mul_apply, add_apply, ← bsum_add]; apply bsum_congr; intro y; grind

theorem add_mul (A B : Mat K ys zs) (C : Mat K xs ys) : (A + B) ⬝ C = A ⬝ C + B ⬝ C := by
  ext z x; simp only [mul_apply, add_apply, ← bsum_add]; apply bsum_congr; intro y; grind

@[simp] theorem add_zero (A : Mat K xs ys) : A + zero = A := by ext; simp
@[simp] theorem zero_add (A : Mat K xs ys) : zero + A = A := by ext; simp

theorem add_comm (A B : Mat K xs ys) : A + B = B + A := by ext; simp; grind
theorem add_assoc (A B C : Mat K xs ys) : A + B + C = A + (B + C) := by ext; simp; grind

theorem mul_smul (c : K) (B : Mat K ys zs) (A : Mat K xs ys) : B ⬝ (c •ₘ A) = c •ₘ (B ⬝ A) := by
  ext z x; simp only [mul_apply, smul_apply, bsum_mul_left]; apply bsum_congr; intro y; grind

theorem smul_mul (c : K) (B : Mat K ys zs) (A : Mat K xs ys) : (c •ₘ B) ⬝ A = c •ₘ (B ⬝ A) := by
  ext z x; simp only [mul_apply, smul_apply, bsum_mul_left]; apply bsum_congr; intro y; grind

theorem smul_add (c : K) (A B : Mat K xs ys) : c •ₘ (A + B) = c •ₘ A + c •ₘ B := by
  ext; simp; grind

theorem msum_mul (n : Nat) (f : Fin n → Mat K ys zs) (A : Mat K xs ys) :
    msum n f ⬝ A = msum n (fun i => f i ⬝ A) := by
  ext z x
  simp only [mul_apply, msum_apply, fsum, lsum_mul_right]
  unfold bsum; rw [lsum_comm]

theorem mul_msum (n : Nat) (B : Mat K ys zs) (f : Fin n → Mat K xs ys) :
    B ⬝ msum n f = msum n (fun i => B ⬝ f i) := by
  ext z x
  simp only [mul_apply, msum_apply, fsum, lsum_mul_left]
  unfold bsum; rw [lsum_comm]

theorem ite_mul (p : Prop) [Decidable p] (A A' : Mat K ys zs) (B : Mat K xs ys) :
    (if p then A else A') ⬝ B = if p then A ⬝ B else A' ⬝ B := by
  split <;> rfl

theorem mul_ite (p : Prop) [Decidable p] (A : Mat K ys zs) (B B' : Mat K xs ys) :
    A ⬝ (if p then B else B') = if p then A ⬝ B else A ⬝ B' := by
  split <;> rfl

/-- Kronecker delta for sums of matrices. -/
theorem msum_ite_eq (n : Nat) (j : Fin n) (f : Fin n → Mat K xs ys) :
    msum n (fun i => if i = j then f i else zero) = f j := by
  ext y x
  simp only [msum_apply]
  have : (fun i => (if i = j then f i else zero) y x) = (fun i => if i = j then f i y x else 0) := by
    funext i; split <;> rfl
  rw [this, fsum_ite_eq]

theorem msum_ite_eq' (n : Nat) (j : Fin n) (f : Fin n → Mat K xs ys) :
    msum n (fun i => if j = i then f i else zero) = f j := by
  ext y x
  simp only [msum_apply]
  have : (fun i => (if j = i then f i else zero) y x) = (fun i => if j = i then f i y x else 0) := by
    funext i; split <;> rfl
  rw [this, fsum_ite_eq']

theorem msum_congr {n : Nat} {f g : Fin n → Mat K xs ys} (h : ∀ i, f i = g i) :
    msum n f = msum n g := by
  rw [show f = g from funext h]

/-! ### Kronecker products -/

theorem kron_mul_kron (A : Mat K ys zs) (B : Mat K vs ws) (C : Mat K xs ys) (D : Mat K us vs) :
    (A ⊗ₖ B) ⬝ (C ⊗ₖ D) = (A ⬝ C) ⊗ₖ (B ⬝ D) := by
  ext z x
  rw [← Basis.append_split z, ← Basis.append_split x]
  simp only [mul_apply, kron_apply_append]
  rw [bsum_append]
  simp only [kron_apply_append]
  rw [bsum_mul_right]
  apply bsum_congr; intro a
  rw [bsum_mul_left]
  apply bsum_congr; intro b; grind

theorem kron_id : (id xs : Mat K xs xs) ⊗ₖ (id us) = id (xs ++ us) := by
  ext y x
  rw [← Basis.append_split y, ← Basis.append_split x]
  simp only [kron_apply_append, id_apply, Basis.append_inj]
  by_cases h₁ : (Basis.split y).1 = (Basis.split x).1 <;>
    by_cases h₂ : (Basis.split y).2 = (Basis.split x).2 <;> simp [h₁, h₂]

theorem kron_add_left (A B : Mat K xs ys) (C : Mat K us vs) :
    (A + B) ⊗ₖ C = A ⊗ₖ C + B ⊗ₖ C := by
  ext y x; simp only [kron_apply, add_apply]; grind

theorem kron_add_right (A : Mat K xs ys) (B C : Mat K us vs) :
    A ⊗ₖ (B + C) = A ⊗ₖ B + A ⊗ₖ C := by
  ext y x; simp only [kron_apply, add_apply]; grind

@[simp] theorem kron_zero_right (A : Mat K xs ys) : A ⊗ₖ (zero : Mat K us vs) = zero := by
  ext y x; simp [kron_apply]

@[simp] theorem kron_zero_left (B : Mat K us vs) : (zero : Mat K xs ys) ⊗ₖ B = zero := by
  ext y x; simp [kron_apply]

theorem kron_smul_left (c : K) (A : Mat K xs ys) (B : Mat K us vs) :
    (c •ₘ A) ⊗ₖ B = c •ₘ (A ⊗ₖ B) := by
  ext y x; simp only [kron_apply, smul_apply]; grind

/-! ### Monomial, permutation and diagonal matrices -/

/-- Right multiplication by a function matrix substitutes the column. -/
@[simp] theorem mul_ofFun_apply (A : Mat K ys zs) (σ : Basis xs → Basis ys) (z x) :
    (A ⬝ ofFun σ) z x = A z (σ x) := by
  simp [mul_apply]

/-- Left multiplication by a bijection matrix substitutes the row with the inverse. -/
theorem ofFun_mul_apply (σ : Basis ys → Basis zs) (τ : Basis zs → Basis ys)
    (hσ : ∀ y z, σ y = z ↔ y = τ z) (A : Mat K xs ys) (z x) :
    (ofFun σ ⬝ A) z x = A (τ z) x := by
  simp only [mul_apply, ofFun_apply, K_ite_mul, K_one_mul, K_zero_mul]
  have : (fun y => if σ y = z then A y x else 0) = (fun y => if y = τ z then A y x else 0) := by
    funext y; by_cases h : y = τ z
    · simp [h, (hσ (τ z) z).mpr rfl]
    · have h' : ¬ σ y = z := fun e => h ((hσ y z).mp e)
      simp [h, h']
  rw [this, bsum_ite_eq]

theorem ofFun_comp (σ₂ : Basis ys → Basis zs) (σ₁ : Basis xs → Basis ys) :
    (ofFun σ₂ ⬝ ofFun σ₁ : Mat K xs zs) = ofFun (fun x => σ₂ (σ₁ x)) := by
  ext z x; simp [mul_ofFun_apply]

theorem ofFun_id : (ofFun (fun x => x) : Mat K xs xs) = id xs := by
  ext y x; by_cases h : y = x
  · subst h; simp [id_apply]
  · have h' : ¬ x = y := fun e => h e.symm
    simp [id_apply, h, h']

theorem diag_mul_diag (φ ψ : Basis xs → K) :
    (diag φ ⬝ diag ψ : Mat K xs xs) = diag (fun x => φ x * ψ x) := by
  ext y x
  simp only [mul_apply, diag_apply, K_ite_mul, K_zero_mul]
  by_cases h : x = y
  · subst h
    have : (fun b => if b = x then (if x = b then φ b * ψ x else 0) else 0) =
        (fun b => if b = x then φ x * ψ x else 0) := by
      funext b; by_cases hb : b = x
      · subst hb; simp
      · simp [hb]
    simp only [K_mul_ite, K_mul_zero, ite_true]
    rw [this, bsum_ite_eq]
  · have : (fun b => if b = y then (if x = b then φ b * ψ x else 0) else 0) = (fun _ => (0 : K)) := by
      funext b; by_cases hb : b = y
      · subst hb; simp [h]
      · simp [hb]
    simp only [K_mul_ite, K_mul_zero, h, ite_false]
    rw [this, bsum_zero]

theorem diag_add (φ ψ : Basis xs → K) : diag φ + diag ψ = diag (fun x => φ x + ψ x) := by
  ext y x; simp only [add_apply, diag_apply]; split <;> simp

theorem diag_one : (diag (fun _ => 1) : Mat K xs xs) = id xs := ofFun_id

theorem diag_zero : (diag (fun _ => 0) : Mat K xs xs) = zero := by
  ext y x; simp only [diag_apply, zero_apply]; split <;> rfl

theorem diag_congr {φ ψ : Basis xs → K} (h : ∀ x, φ x = ψ x) : (diag φ : Mat K xs xs) = diag ψ := by
  rw [show φ = ψ from funext h]

/-! ### Mux (control last) -/

theorem ind_mul_ind (a b : Fin 2) (x : Basis [2]) :
    (ind a x : K) * ind b x = if a = b then ind a x else 0 := by
  unfold ind
  by_cases h : a = b
  · subst h; split <;> simp
  · simp only [h, ite_false]
    by_cases ha : x.1 = a
    · have hb : ¬ x.1 = b := fun e => h (ha.symm.trans e)
      simp [ha, h]
    · simp [ha]

theorem proj_mul_proj (a b : Fin 2) :
    (proj a ⬝ proj b : Mat K [2] [2]) = if a = b then proj a else zero := by
  unfold proj
  rw [diag_mul_diag]
  split
  · next h => subst h; exact diag_congr fun x => by rw [ind_mul_ind]; simp
  · next h => rw [← diag_zero]; exact diag_congr fun x => by rw [ind_mul_ind]; simp [h]

theorem proj_add_proj : (proj 0 : Mat K [2] [2]) + (proj 1 : Mat K [2] [2]) = id [2] := by
  unfold proj
  rw [diag_add, ← diag_one]
  apply diag_congr
  intro x
  obtain ⟨i, u⟩ := x
  unfold ind
  match i with
  | ⟨0, _⟩ => simp
  | ⟨1, _⟩ => simp

theorem mux_mul_mux (A B : Mat K ys zs) (C D : Mat K xs ys) :
    mux A B ⬝ mux C D = mux (A ⬝ C) (B ⬝ D) := by
  unfold mux
  show (kron A (proj 0) + kron B (proj 1)) ⬝ (kron C (proj 0) + kron D (proj 1)) =
    kron (A ⬝ C) (proj 0) + kron (B ⬝ D) (proj 1)
  rw [add_mul, mul_add, mul_add]
  simp only [kron_mul_kron, proj_mul_proj]
  simp

theorem mux_id : (mux (id xs) (id xs) : Mat K (xs ++ [2]) (xs ++ [2])) = id (xs ++ [2]) := by
  unfold mux
  show (kron (id xs) (proj 0) : Mat K (xs ++ [2]) (xs ++ [2])) + kron (id xs) (proj 1) = _
  rw [← kron_add_right, proj_add_proj, kron_id]

theorem mux_apply (A B : Mat K xs ys) (y : Basis ys) (x : Basis xs) (c' c : Fin 2) :
    mux A B (Basis.append y (c', ())) (Basis.append x (c, ())) =
      if c' = c then (if c = 0 then A y x else B y x) else 0 := by
  unfold mux proj ind
  simp only [add_apply', kron_apply_append, diag_apply]
  match c', c with
  | ⟨0, _⟩, ⟨0, _⟩ => simp
  | ⟨0, _⟩, ⟨1, _⟩ => simp
  | ⟨1, _⟩, ⟨0, _⟩ => simp
  | ⟨1, _⟩, ⟨1, _⟩ => simp

/-! ### Traces -/

theorem trace_mul_comm (A : Mat K xs ys) (B : Mat K ys xs) : trace (A ⬝ B) = trace (B ⬝ A) := by
  simp only [trace, mul_apply]
  rw [bsum_comm]
  apply bsum_congr; intro y; apply bsum_congr; intro x; grind

theorem ptraceR_kron (A : Mat K ys ys) (B : Mat K zs zs) :
    ptraceR ys zs (A ⊗ₖ B) = trace B •ₘ A := by
  ext y y'
  simp only [ptraceR, kron_apply_append, smul_apply, trace]
  rw [bsum_mul_right]
  apply bsum_congr; intro z; grind

theorem ptraceL_kron (A : Mat K ys ys) (B : Mat K zs zs) :
    ptraceL ys zs (A ⊗ₖ B) = trace A •ₘ B := by
  ext z z'
  simp only [ptraceL, kron_apply_append, smul_apply, trace, bsum_mul_right]

theorem trace_kron (A : Mat K ys ys) (B : Mat K zs zs) : trace (A ⊗ₖ B) = trace A * trace B := by
  simp only [trace]
  rw [bsum_append]
  simp only [kron_apply_append, bsum_mul_right]
  apply bsum_congr; intro a; rw [bsum_mul_left]

theorem trace_ptraceR (A : Mat K (ys ++ zs) (ys ++ zs)) : trace (ptraceR ys zs A) = trace A := by
  simp only [trace, ptraceR]; rw [bsum_append]

end Ring

/-! ### Adjoints and unitarity -/

section Star
variable {K : Type} [Scalar K] {xs ys zs ws us vs : Ports}

/-- Conjugate transpose (`†`). -/
def adj (A : Mat K xs ys) : Mat K ys xs := fun x y => star (A y x)

/-- Conjugate transpose. -/
scoped postfix:max "†" => Mat.adj

/-- `A†A = I`. -/
def Isometry (A : Mat K xs ys) : Prop := A† ⬝ A = id xs

/-- `A†A = I` and `AA† = I`. -/
def Unitary (A : Mat K xs ys) : Prop := Isometry A ∧ A ⬝ A† = id ys

@[simp] theorem adj_apply (A : Mat K xs ys) (x y) : A† x y = star (A y x) := rfl

@[simp] theorem star_ite (p : Prop) [Decidable p] (a b : K) :
    star (if p then a else b) = if p then star a else star b := by
  split <;> rfl

@[simp] theorem adj_adj (A : Mat K xs ys) : A†† = A := by ext; simp

@[simp] theorem adj_id : (id xs : Mat K xs xs)† = id xs := by
  ext y x; simp only [adj_apply, id_apply, star_ite, star_one', star_zero]
  by_cases h : y = x
  · simp [h]
  · have h' : ¬ x = y := fun e => h e.symm
    simp [h, h']

@[simp] theorem adj_zero : (zero : Mat K xs ys)† = zero := by ext; simp

/-- `(BA)† = A†B†` (`dagger_comp`). -/
theorem adj_mul (B : Mat K ys zs) (A : Mat K xs ys) : (B ⬝ A)† = A† ⬝ B† := by
  ext x z
  simp only [adj_apply, mul_apply, bsum_star, star_mul']
  apply bsum_congr; intro y; grind

theorem adj_add (A B : Mat K xs ys) : (A + B)† = A† + B† := by
  ext; simp [star_add']

theorem adj_smul (c : K) (A : Mat K xs ys) : (c •ₘ A)† = star c •ₘ A† := by
  ext; simp [star_mul']

theorem adj_msum (n : Nat) (f : Fin n → Mat K xs ys) : (msum n f)† = msum n (fun i => (f i)†) := by
  ext; simp [fsum, lsum_star]

theorem adj_kron (A : Mat K xs ys) (B : Mat K us vs) : (A ⊗ₖ B)† = A† ⊗ₖ B† := by
  ext; simp [kron_apply, star_mul']

theorem adj_ite (p : Prop) [Decidable p] (A B : Mat K xs ys) :
    (if p then A else B)† = if p then A† else B† := by
  split <;> rfl

theorem adj_diag (φ : Basis xs → K) : (diag φ)† = diag (fun x => star (φ x)) := by
  ext y x
  simp only [adj_apply, diag_apply, star_ite, star_zero]
  by_cases h : x = y
  · subst h; simp
  · have h' : ¬ y = x := fun e => h e.symm
    simp [h, h']

theorem adj_ofFun (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hσ : ∀ x y, σ x = y ↔ x = τ y) : (ofFun σ : Mat K xs ys)† = ofFun τ := by
  ext x y
  simp only [adj_apply, ofFun_apply, star_ite, star_one', star_zero]
  by_cases h : σ x = y
  · simp [h, ((hσ x y).mp h).symm]
  · have h' : ¬ τ y = x := fun e => h ((hσ x y).mpr e.symm)
    simp [h, h']

theorem adj_proj (b : Fin 2) : (proj b : Mat K [2] [2])† = proj b := by
  unfold proj; rw [adj_diag]; apply diag_congr; intro x; unfold ind; split <;> simp

theorem adj_mux (A B : Mat K xs ys) : (mux A B)† = mux A† B† := by
  unfold mux
  show (kron A (proj 0) + kron B (proj 1))† = kron A† (proj 0) + kron B† (proj 1)
  rw [adj_add, adj_kron, adj_kron, adj_proj, adj_proj]

theorem adj_blk {w : Nat} (U : Mat K (w :: xs) (w :: ys)) (i j : Fin w) :
    (blk U i j)† = blk U† j i := by
  ext; simp

theorem trace_adj (A : Mat K xs xs) : trace A† = star (trace A) := by
  simp [trace, bsum_star]

/-! #### Unitarity closure (`IsUnitary` preservation) -/

theorem Unitary.isometry {A : Mat K xs ys} (h : Unitary A) : Isometry A := h.1

theorem Isometry.id : Isometry (id xs : Mat K xs xs) := by
  unfold Isometry; rw [adj_id, id_mul]

theorem Unitary.id : Unitary (id xs : Mat K xs xs) := by
  refine ⟨Isometry.id, ?_⟩; rw [adj_id, id_mul]

theorem Isometry.mul {B : Mat K ys zs} {A : Mat K xs ys} (hB : Isometry B) (hA : Isometry A) :
    Isometry (B ⬝ A) := by
  unfold Isometry at *
  rw [adj_mul, mul_assoc, ← mul_assoc B† B A, hB, id_mul, hA]

theorem Unitary.mul {B : Mat K ys zs} {A : Mat K xs ys} (hB : Unitary B) (hA : Unitary A) :
    Unitary (B ⬝ A) := by
  refine ⟨hB.1.mul hA.1, ?_⟩
  rw [adj_mul, mul_assoc, ← mul_assoc A A† B†, hA.2, id_mul, hB.2]

theorem Unitary.adj {A : Mat K xs ys} (h : Unitary A) : Unitary A† := by
  refine ⟨?_, ?_⟩
  · unfold Isometry; rw [adj_adj]; exact h.2
  · rw [adj_adj]; exact h.1

theorem Isometry.kron {A : Mat K xs ys} {B : Mat K us vs} (hA : Isometry A) (hB : Isometry B) :
    Isometry (A ⊗ₖ B) := by
  unfold Isometry at *
  rw [adj_kron, kron_mul_kron, hA, hB, kron_id]

theorem Unitary.kron {A : Mat K xs ys} {B : Mat K us vs} (hA : Unitary A) (hB : Unitary B) :
    Unitary (A ⊗ₖ B) := by
  refine ⟨hA.1.kron hB.1, ?_⟩
  rw [adj_kron, kron_mul_kron, hA.2, hB.2, kron_id]

theorem Isometry.mux {A B : Mat K xs ys} (hA : Isometry A) (hB : Isometry B) :
    Isometry (mux A B) := by
  unfold Isometry at *
  rw [adj_mux, mux_mul_mux, hA, hB, mux_id]

theorem Unitary.mux {A B : Mat K xs ys} (hA : Unitary A) (hB : Unitary B) : Unitary (mux A B) := by
  refine ⟨hA.1.mux hB.1, ?_⟩
  rw [adj_mux, mux_mul_mux, hA.2, hB.2, mux_id]

theorem Unitary.castPorts {xs' ys' : Ports} (h₁ : xs = xs') (h₂ : ys = ys') {A : Mat K xs ys}
    (h : Unitary A) : Unitary (castPorts h₁ h₂ A) := by
  subst h₁; subst h₂; exact h

/-- A monomial matrix with a bijective `σ` and unit-modulus phases is unitary. -/
theorem Unitary.monomial (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hτσ : ∀ x, τ (σ x) = x) (hστ : ∀ y, σ (τ y) = y) (φ : Basis xs → K)
    (hφ : ∀ x, star (φ x) * φ x = 1) : Unitary (monomial σ φ) := by
  have hσ : ∀ x y, σ x = y ↔ x = τ y := fun x y =>
    ⟨fun e => by rw [← e, hτσ], fun e => by rw [e, hστ]⟩
  refine ⟨?_, ?_⟩
  · ext x' x
    rw [mul_apply]
    have e : ∀ y, (Mat.monomial σ φ)† x' y * Mat.monomial σ φ y x =
        if y = σ x' then (if σ x = σ x' then star (φ x') * φ x else 0) else 0 := by
      intro y
      simp only [adj_apply, Mat.monomial_apply]
      by_cases h : y = σ x'
      · subst h; by_cases h2 : σ x = σ x' <;> simp [h2]
      · have h' : ¬ σ x' = y := fun e => h e.symm
        simp [h, h']
    rw [bsum_congr e, bsum_ite_eq, id_apply]
    by_cases hx : x' = x
    · subst hx; simp [hφ]
    · have : ¬ σ x = σ x' := fun e => hx (by rw [← hτσ x', ← e, hτσ])
      simp [hx, this]
  · ext y' y
    rw [mul_apply]
    have e : ∀ x, Mat.monomial σ φ y' x * (Mat.monomial σ φ)† x y =
        if x = τ y' then (if y' = y then φ (τ y') * star (φ (τ y')) else 0) else 0 := by
      intro x
      simp only [adj_apply, Mat.monomial_apply]
      by_cases h : x = τ y'
      · subst h; by_cases h2 : y' = y
        · subst h2; simp [hστ]
        · simp [hστ, h2]
      · have h' : ¬ σ x = y' := fun e => h ((hσ x y').mp e)
        simp [h, h']
    rw [bsum_congr e, bsum_ite_eq, id_apply]
    by_cases hy : y' = y
    · subst hy; have := hφ (τ y'); simp; grind
    · simp [hy]

theorem Unitary.ofFun (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hτσ : ∀ x, τ (σ x) = x) (hστ : ∀ y, σ (τ y) = y) : Unitary (ofFun σ : Mat K xs ys) :=
  Unitary.monomial σ τ hτσ hστ _ (fun _ => by simp)

end Star

end Mat

end Qif
