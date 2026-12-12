import QifProof.Linear.Mat

/-!
# Direct sums of single-wire matrices

`Mat.dsum A B : Mat K [m + n] [m' + n']` is the block-diagonal `A ⊕ B` (the sector combination of
the optional qudit rule, `qif-machine.tex` §4, and plan §2.5).  It is functorial
(`dsum_mul_dsum`, `dsum_id`), commutes with `†` (`adj_dsum`) and preserves isometries and
unitaries.
-/

namespace Qif

namespace Mat

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {m m' m'' n n' n'' : Nat}

/-- Direct sum of single-wire matrices: `A ⊕ B` on `[m + n] → [m' + n']`. -/
def dsum (A : Mat K [m] [m']) (B : Mat K [n] [n']) : Mat K [m + n] [m' + n'] := fun y x =>
  Fin.addCases (motive := fun _ => K)
    (fun i => Fin.addCases (motive := fun _ => K) (fun j => A (i, ()) (j, ())) (fun _ => 0) x.1)
    (fun i => Fin.addCases (motive := fun _ => K) (fun _ => 0) (fun j => B (i, ()) (j, ())) x.1)
    y.1

section
variable (A : Mat K [m] [m']) (B : Mat K [n] [n'])
theorem dsum_ll (i : Fin m') (j : Fin m) :
    dsum A B (Fin.castAdd n' i, ()) (Fin.castAdd n j, ()) = A (i, ()) (j, ()) := by
  simp [dsum]
theorem dsum_lr (i : Fin m') (j : Fin n) :
    dsum A B (Fin.castAdd n' i, ()) (Fin.natAdd m j, ()) = 0 := by
  simp [dsum]
theorem dsum_rl (i : Fin n') (j : Fin m) :
    dsum A B (Fin.natAdd m' i, ()) (Fin.castAdd n j, ()) = 0 := by
  simp [dsum]
theorem dsum_rr (i : Fin n') (j : Fin n) :
    dsum A B (Fin.natAdd m' i, ()) (Fin.natAdd m j, ()) = B (i, ()) (j, ()) := by
  simp [dsum]
end

omit [Lean.Grind.CommRing K] in
/-- Entry-wise extensionality on a single wire `[m + n]`, by the four blocks. -/
theorem ext_dsum {C D : Mat K [m + n] [m' + n']}
    (hll : ∀ i j, C (Fin.castAdd n' i, ()) (Fin.castAdd n j, ()) =
      D (Fin.castAdd n' i, ()) (Fin.castAdd n j, ()))
    (hlr : ∀ i j, C (Fin.castAdd n' i, ()) (Fin.natAdd m j, ()) =
      D (Fin.castAdd n' i, ()) (Fin.natAdd m j, ()))
    (hrl : ∀ i j, C (Fin.natAdd m' i, ()) (Fin.castAdd n j, ()) =
      D (Fin.natAdd m' i, ()) (Fin.castAdd n j, ()))
    (hrr : ∀ i j, C (Fin.natAdd m' i, ()) (Fin.natAdd m j, ()) =
      D (Fin.natAdd m' i, ()) (Fin.natAdd m j, ())) : C = D := by
  ext ⟨i, ⟨⟩⟩ ⟨j, ⟨⟩⟩
  induction i using Fin.addCases <;> induction j using Fin.addCases
  · exact hll _ _
  · exact hlr _ _
  · exact hrl _ _
  · exact hrr _ _

theorem bsum_dsum (f : Basis [m + n] → K) :
    bsum [m + n] f = fsum m (fun i => f (Fin.castAdd n i, ())) +
      fsum n (fun j => f (Fin.natAdd m j, ())) := by
  rw [bsum_single, fsum_add_split]

theorem dsum_mul_dsum (A : Mat K [m'] [m'']) (B : Mat K [n'] [n'']) (C : Mat K [m] [m'])
    (D : Mat K [n] [n']) : dsum A B ⬝ dsum C D = dsum (A ⬝ C) (B ⬝ D) := by
  apply ext_dsum <;> intro i j <;>
    simp only [mul_apply, bsum_single, fsum_add_split, dsum, Fin.addCases_left,
      Fin.addCases_right, K_mul_zero, K_zero_mul, fsum_zero, K_add_zero, K_zero_add]

theorem dsum_id : dsum (id [m] : Mat K [m] [m]) (id [n]) = id [m + n] := by
  apply ext_dsum <;> intro i j <;>
    simp only [dsum, Fin.addCases_left, Fin.addCases_right, id_apply, Prod.mk.injEq, and_true] <;>
    simp [Fin.ext_iff] <;> omega

end Ring

section Star
variable {K : Type} [Scalar K] {m m' n n' : Nat}

theorem adj_dsum (A : Mat K [m] [m']) (B : Mat K [n] [n']) : (dsum A B)† = dsum A† B† := by
  apply ext_dsum <;> intro i j <;>
    simp only [adj_apply, dsum, Fin.addCases_left, Fin.addCases_right, star_zero]

theorem Isometry.dsum {A : Mat K [m] [m']} {B : Mat K [n] [n']} (hA : A.Isometry)
    (hB : B.Isometry) : (dsum A B).Isometry := by
  unfold Isometry at *
  rw [adj_dsum, dsum_mul_dsum, hA, hB, dsum_id]

theorem Unitary.dsum {A : Mat K [m] [m']} {B : Mat K [n] [n']} (hA : A.Unitary)
    (hB : B.Unitary) : (dsum A B).Unitary :=
  ⟨hA.1.dsum hB.1, by rw [adj_dsum, dsum_mul_dsum, hA.2, hB.2, dsum_id]⟩

end Star

end Mat
end Qif
