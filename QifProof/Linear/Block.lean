import QifProof.Linear.Mat

/-!
# Block calculus along a leading wire

For `U : Mat K (w :: xs) (w :: ys)` the blocks `blk U i j : Mat K xs ys` (`i` output, `j` input)
multiply like the entries of a `w × w` matrix (`blk_mul`), and `U` is determined by its blocks
(`blk_ext`).  `liftL e = e ⊗ I` and `liftR b = I ⊗ b` have scalar resp. diagonal blocks.
Used for Lemma 1 (`QifProof/Circuit/Close.lean`).
-/

namespace Qif

namespace Mat

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {w : Nat} {xs ys zs : Ports}

theorem msum_zero (n : Nat) : msum n (fun _ => (zero : Mat K xs ys)) = zero := by
  ext y x; simp [fsum, lsum_zero]

theorem msum_ite_const (n : Nat) (p : Prop) [Decidable p] (f : Fin n → Mat K xs ys) :
    msum n (fun i => if p then f i else zero) = if p then msum n f else zero := by
  by_cases h : p
  · simp only [h, ite_true]
  · simp only [h, ite_false, msum_zero]

theorem msum_comm (n m : Nat) (f : Fin n → Fin m → Mat K xs ys) :
    msum n (fun i => msum m (fun j => f i j)) = msum m (fun j => msum n (fun i => f i j)) := by
  ext y x
  simp only [msum_apply]
  exact lsum_comm _ _ _

theorem smul_zero (c : K) : c •ₘ (zero : Mat K xs ys) = zero := by
  ext; simp

omit [Lean.Grind.CommRing K] in
theorem blk_ext {A B : Mat K (w :: xs) (w :: ys)} (h : ∀ i j, blk A i j = blk B i j) : A = B := by
  ext ⟨i, y⟩ ⟨j, x⟩
  have := h i j
  exact (show blk A i j y x = blk B i j y x by rw [this])

theorem blk_mul (A : Mat K (w :: ys) (w :: zs)) (B : Mat K (w :: xs) (w :: ys)) (i j : Fin w) :
    blk (A ⬝ B) i j = msum w (fun r => blk A i r ⬝ blk B r j) := by
  ext y x
  simp only [blk_apply, msum_apply, mul_apply]
  rw [bsum_cons]

theorem blk_id (i j : Fin w) :
    blk (id (w :: xs) : Mat K (w :: xs) (w :: xs)) i j = if i = j then id xs else zero := by
  ext y x
  simp only [blk_apply, id_apply, Prod.mk.injEq]
  by_cases h : i = j <;> simp [h, id_apply]

/-- `e ⊗ I` on the leading wire. -/
def liftL (e : Mat K [w] [w]) : Mat K (w :: xs) (w :: xs) := e ⊗ₖ id xs

/-- `I ⊗ b` on the wires after the leading one. -/
def liftR (b : Mat K xs ys) : Mat K (w :: xs) (w :: ys) := id [w] ⊗ₖ b

/-- The matrix unit `|p⟩⟨q|` on one wire. -/
def munit (p q : Fin w) : Mat K [w] [w] := fun y x => if y.1 = p ∧ x.1 = q then 1 else 0

theorem blk_liftL (e : Mat K [w] [w]) (s r : Fin w) :
    blk (liftL (xs := xs) e) s r = e (s, ()) (r, ()) •ₘ id xs := rfl

theorem blk_liftL_munit (p q s r : Fin w) :
    blk (liftL (xs := xs) (munit (K := K) p q)) s r =
      if s = p then (if r = q then id xs else zero) else zero := by
  ext y x
  show munit p q (s, ()) (r, ()) * (id xs : Mat K xs xs) y x = _
  unfold munit
  by_cases h1 : s = p <;> by_cases h2 : r = q <;> simp [h1, h2]

theorem blk_liftR (b : Mat K xs ys) (i j : Fin w) :
    blk (liftR (w := w) b) i j = if i = j then b else zero := by
  ext y x
  show (id [w] : Mat K [w] [w]) (i, ()) (j, ()) * b y x = _
  by_cases h : i = j <;> simp [h, id_apply]

/-- `A ⊗ I = B ⊗ I` forces `A = B` when the identity factor is non-empty. -/
theorem kron_id_cancel {us : Ports} {A B : Mat K xs ys} (u₀ : Basis us)
    (h : (A ⊗ₖ id us : Mat K (xs ++ us) (ys ++ us)) = B ⊗ₖ id us) : A = B := by
  ext y x
  have := congrArg
    (fun M : Mat K (xs ++ us) (ys ++ us) => M (Basis.append y u₀) (Basis.append x u₀)) h
  simpa only [kron_apply_append, id_apply, ite_true, K_mul_one] using this

end Ring

section Star
variable {K : Type} [Scalar K] {w : Nat} {xs ys : Ports}

theorem blk_adj (A : Mat K (w :: xs) (w :: ys)) (i j : Fin w) : blk A† i j = (blk A j i)† :=
  (adj_blk A j i).symm

theorem Unitary.of_kron_id {us : Ports} {A : Mat K xs ys} (u₀ : Basis us)
    (h : (A ⊗ₖ Mat.id us : Mat K (xs ++ us) (ys ++ us)).Unitary) : A.Unitary := by
  obtain ⟨h1, h2⟩ := h
  unfold Isometry at h1
  rw [adj_kron, adj_id, kron_mul_kron, mul_id, ← kron_id] at h1
  rw [adj_kron, adj_id, kron_mul_kron, mul_id, ← kron_id] at h2
  exact ⟨kron_id_cancel u₀ h1, kron_id_cancel u₀ h2⟩

end Star

end Mat

end Qif
