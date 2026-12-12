import QifProof.Linear.Mat

/-!
# Routing matrices: block swaps and regroupings

Both are permutation matrices (`Mat.ofFun` of a bijection of basis states), hence unitary.
`kron_bswap` is the naturality of the block swap: `SWAP ∘ (A ⊗ B) = (B ⊗ A) ∘ SWAP`.
-/

namespace Qif

namespace Basis

theorem bswap_iff {xs ys : Ports} (c : Basis (xs ++ ys)) (d : Basis (ys ++ xs)) :
    bswap c = d ↔ c = bswap d :=
  ⟨fun h => by rw [← h, bswap_bswap], fun h => by rw [h, bswap_bswap]⟩

/-- The regrouping bijection: the same big-endian flat index, read with other dimensions. -/
def regroup {xs ys : Ports} (h : xs.prod = ys.prod) (x : Basis xs) : Basis ys :=
  unflat ys (Fin.cast h (toFin x))

theorem regroup_symm {xs ys : Ports} (h : xs.prod = ys.prod) (x : Basis xs) :
    regroup h.symm (regroup h x) = x := by
  unfold regroup
  rw [toFin_unflat]
  have : Fin.cast h.symm (Fin.cast h (toFin x)) = toFin x := Fin.ext rfl
  rw [this, unflat_toFin]

theorem regroup_iff {xs ys : Ports} (h : xs.prod = ys.prod) (x : Basis xs) (y : Basis ys) :
    regroup h x = y ↔ x = regroup h.symm y :=
  ⟨fun e => by rw [← e, regroup_symm], fun e => by rw [e]; exact regroup_symm h.symm y⟩

theorem regroup_self {xs : Ports} (h : xs.prod = xs.prod) (x : Basis xs) : regroup h x = x := by
  unfold regroup
  have : Fin.cast h (toFin x) = toFin x := Fin.ext rfl
  rw [this, unflat_toFin]

/-- On a single empty wire list there is only one basis state. -/
theorem nil_eq (a b : Basis []) : a = b := rfl

end Basis

namespace Mat

section Ring
variable {K : Type} [Lean.Grind.CommRing K] {xs ys zs us vs : Ports}

/-- The block swap `|a⟩|b⟩ ↦ |b⟩|a⟩`. -/
def bswapMat (xs ys : Ports) : Mat K (xs ++ ys) (ys ++ xs) := ofFun (Basis.bswap (xs := xs) (ys := ys))

/-- The regrouping permutation. -/
def regroupMat (xs ys : Ports) (h : xs.prod = ys.prod) : Mat K xs ys := ofFun (Basis.regroup h)

theorem bswapMat_mul_apply (A : Mat K zs (xs ++ ys)) (z : Basis (ys ++ xs)) (x : Basis zs) :
    (bswapMat xs ys ⬝ A) z x = A (Basis.bswap z) x :=
  ofFun_mul_apply _ _ Basis.bswap_iff A z x

@[simp] theorem mul_bswapMat_apply (A : Mat K (ys ++ xs) zs) (z : Basis zs) (x : Basis (xs ++ ys)) :
    (A ⬝ bswapMat xs ys) z x = A z (Basis.bswap x) :=
  mul_ofFun_apply A _ z x

theorem bswapMat_mul_bswapMat : (bswapMat ys xs ⬝ bswapMat xs ys : Mat K _ _) = id (xs ++ ys) := by
  unfold bswapMat; rw [ofFun_comp]; simp only [Basis.bswap_bswap]; exact ofFun_id

/-- Naturality of the block swap. -/
theorem kron_bswap (A : Mat K xs ys) (B : Mat K us vs) :
    bswapMat ys vs ⬝ (A ⊗ₖ B) = (B ⊗ₖ A) ⬝ bswapMat xs us := by
  ext z x
  rw [bswapMat_mul_apply, mul_bswapMat_apply]
  rw [← Basis.append_split z, ← Basis.append_split x]
  simp only [Basis.bswap_append, kron_apply_append]
  grind

/-- `ofFun` on the empty wire list is the identity. -/
theorem ofFun_nil (σ : Basis [] → Basis []) : (ofFun σ : Mat K [] []) = id [] := by
  ext y x; simp [id_apply, Basis.nil_eq]

end Ring

section Star
variable {K : Type} [Scalar K] {xs ys : Ports}

theorem Unitary.bswapMat (xs ys : Ports) : Unitary (Mat.bswapMat xs ys : Mat K _ _) :=
  Unitary.ofFun _ _ Basis.bswap_bswap Basis.bswap_bswap

theorem Unitary.regroupMat (xs ys : Ports) (h : xs.prod = ys.prod) :
    Unitary (Mat.regroupMat xs ys h : Mat K _ _) :=
  Unitary.ofFun _ _ (Basis.regroup_symm h) (Basis.regroup_symm h.symm)

theorem adj_bswapMat (xs ys : Ports) : (bswapMat xs ys : Mat K _ _)† = bswapMat ys xs :=
  adj_ofFun _ _ Basis.bswap_iff

theorem regroupMat_self (xs : Ports) (h : xs.prod = xs.prod) :
    (regroupMat xs xs h : Mat K xs xs) = id xs := by
  unfold regroupMat
  rw [show Basis.regroup h = fun x => x from funext (Basis.regroup_self h)]
  exact ofFun_id

end Star

end Mat

end Qif
