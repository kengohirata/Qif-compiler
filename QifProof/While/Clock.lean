import QifProof.Linear.Mat

/-!
# Quantum Wait-Position Clock & SWAP Operational Algebra

Formalizes §5 of `docs/operational-semantics.tex` and §5 of `docs/manual.md`:
* The position register `(p₀, p₁, …, p_J)` on `J + 1` qubits (`posPorts J`), the one-hot
  basis states `oneHotBasis k`, and the one-hot subspace predicate `InOneHot`.
* Controlled execution of ordinary gates `ctrlRun G` / `ctrlGate G g` (active iff `p₀ = 1 ∧ g`)
  and wait instructions `waitGate j g` (`SWAP(p₀, p_j)` controlled on `g` without `p₀ = 1`).
* Proofs on the one-hot subspace:
  1. Both `ctrlGate G g` (and `ctrlRun G`) and `waitGate j g` are unitary (under `G.Unitary`
     and `RespectsGuard G g` for `ctrlGate`) and preserve `InOneHot`.
  2. Waiting components (`p_k = 1` for `k ≠ 0, j`) are completely untouched by both `ctrlGate G g`
     and `waitGate j g`.
  3. The Fundamental SWAP-Clock Recurrence (`docs/operational-semantics.tex` §5.2):
     `a_out(r) = (I - P) a_in(r) + P a_in(r - 1)` (with `a_in(-1) = 0`) and wait-slot update
     `w_after(r) = P a_in(r)`, together with the formal transfer polynomial identity (eq. (10)):
     `roundReturned L v₀ r = (transferPoly L r) ⬝ v₀`.
-/

namespace Qif
namespace While

open scoped Mat

/-! ## Position register `(p₀, …, p_J)` and one-hot subspace -/

/-- The `J + 1` position qubits `(p₀, p₁, …, p_J)`. -/
@[reducible] def posPorts (J : Nat) : Ports := List.replicate (J + 1) 2

/-- Bit-vector view of the `J + 1` position qubits. -/
abbrev PosReg (J : Nat) : Type := Fin (J + 1) → Fin 2

/-- Encode `PosReg J` into `Basis (posPorts J)`. -/
def posToBasis : {J : Nat} → PosReg J → Basis (posPorts J)
  | 0, p => (p 0, ())
  | J + 1, p => (p 0, posToBasis (J := J) (fun i => p i.succ))

/-- Decode `Basis (posPorts J)` into `PosReg J`. -/
def basisToPos : {J : Nat} → Basis (posPorts J) → PosReg J
  | 0, (b, ()) => fun _ => b
  | J + 1, (b, bs) => Fin.cases b (fun i => basisToPos (J := J) bs i)

theorem basisToPos_posToBasis : {J : Nat} → (p : PosReg J) → (i : Fin (J + 1)) →
    basisToPos (posToBasis p) i = p i
  | 0, p, ⟨0, _⟩ => rfl
  | J + 1, p, i => by
    refine Fin.cases rfl (fun j => ?_) i
    exact basisToPos_posToBasis (J := J) (fun k => p k.succ) j

theorem basisToPos_posToBasis_eq {J : Nat} (p : PosReg J) : basisToPos (posToBasis p) = p :=
  funext (basisToPos_posToBasis p)

theorem posToBasis_basisToPos : {J : Nat} → (b : Basis (posPorts J)) →
    posToBasis (basisToPos b) = b
  | 0, (_, ()) => rfl
  | J + 1, (b, bs) => by
    show (b, posToBasis (fun i => Fin.cases b (fun j => basisToPos bs j) i.succ)) = (b, bs)
    congr 1
    exact posToBasis_basisToPos bs

theorem basisToPos_injective {J : Nat} {a b : Basis (posPorts J)}
    (h : basisToPos a = basisToPos b) : a = b := by
  rw [← posToBasis_basisToPos a, ← posToBasis_basisToPos b, h]

/-- Read position bit `i` of a position basis state. -/
def getBit {J : Nat} (b : Basis (posPorts J)) (i : Fin (J + 1)) : Fin 2 := basisToPos b i

/-- The `k`-th one-hot bit vector (`p_k = 1`, all others `0`). -/
def oneHotVec {J : Nat} (k : Fin (J + 1)) : PosReg J := fun i => if i = k then 1 else 0

/-- The `k`-th one-hot basis state `|k⟩_pos` in `Basis (posPorts J)`. -/
def oneHotBasis {J : Nat} (k : Fin (J + 1)) : Basis (posPorts J) := posToBasis (oneHotVec k)

/-- A position bit-vector is one-hot iff it equals `oneHotVec k` for some `k`. -/
def IsOneHot {J : Nat} (p : PosReg J) : Prop := ∃ k : Fin (J + 1), p = oneHotVec k

/-- A position basis state is one-hot iff its decoded bit-vector is one-hot. -/
def IsOneHotB {J : Nat} (b : Basis (posPorts J)) : Prop := IsOneHot (basisToPos b)

theorem getBit_oneHotBasis {J : Nat} (k i : Fin (J + 1)) :
    getBit (oneHotBasis k) i = if i = k then 1 else 0 := by
  simp [getBit, oneHotBasis, basisToPos_posToBasis, oneHotVec]

theorem oneHotBasis_injective {J : Nat} {k₁ k₂ : Fin (J + 1)}
    (h : oneHotBasis (J := J) k₁ = oneHotBasis k₂) : k₁ = k₂ := by
  have hk := congrArg (fun b => getBit b k₁) h
  simp only [getBit_oneHotBasis, ite_true] at hk
  by_cases h12 : k₁ = k₂
  · exact h12
  · simp [h12] at hk

theorem isOneHot_iff_unique {J : Nat} (p : PosReg J) :
    IsOneHot p ↔ ∃ k : Fin (J + 1), p k = 1 ∧ ∀ i, p i = 1 → i = k := by
  constructor
  · rintro ⟨k, rfl⟩
    refine ⟨k, by simp [oneHotVec], fun i hi => ?_⟩
    simp only [oneHotVec] at hi
    by_cases hik : i = k
    · exact hik
    · simp [hik] at hi
  · rintro ⟨k, hk, huniq⟩
    refine ⟨k, funext fun i => ?_⟩
    simp only [oneHotVec]
    by_cases hik : i = k
    · subst hik; simp [hk]
    · have hi1 : p i ≠ 1 := fun e => hik (huniq i e)
      have h01 : ∀ x : Fin 2, x ≠ 1 → x = 0 := by decide
      simp [hik, h01 (p i) hi1]

/-- `k`-th one-hot basis state satisfies `IsOneHotB`. -/
theorem isOneHotB_oneHotBasis {J : Nat} (k : Fin (J + 1)) : IsOneHotB (oneHotBasis k) :=
  ⟨k, basisToPos_posToBasis_eq _⟩

theorem isOneHotB_iff_exists {J : Nat} (b : Basis (posPorts J)) :
    IsOneHotB b ↔ ∃ k : Fin (J + 1), b = oneHotBasis k := by
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, basisToPos_injective (hk.trans (basisToPos_posToBasis_eq _).symm)⟩
  · rintro ⟨k, rfl⟩
    exact isOneHotB_oneHotBasis k

/-- Swap position bits `0` and `j` on `PosReg J`. -/
def swap0 {J : Nat} (j : Fin (J + 1)) (p : PosReg J) : PosReg J :=
  fun i => if i = 0 then p j else if i = j then p 0 else p i

/-- Swap position bits `0` and `j` on `Basis (posPorts J)`. -/
def swapBit0 {J : Nat} (j : Fin (J + 1)) (b : Basis (posPorts J)) : Basis (posPorts J) :=
  posToBasis (swap0 j (basisToPos b))

theorem swap0_invol {J : Nat} (j : Fin (J + 1)) (p : PosReg J) : swap0 j (swap0 j p) = p := by
  funext i
  simp only [swap0]
  by_cases hi0 : i = 0 <;> by_cases hij : i = j <;> by_cases hj0 : j = 0 <;>
    simp [hi0, hij, hj0] <;> grind

theorem swapBit0_invol {J : Nat} (j : Fin (J + 1)) (b : Basis (posPorts J)) :
    swapBit0 j (swapBit0 j b) = b := by
  simp only [swapBit0, basisToPos_posToBasis_eq, swap0_invol, posToBasis_basisToPos]

theorem swapBit0_iff {J : Nat} (j : Fin (J + 1)) (a b : Basis (posPorts J)) :
    swapBit0 j a = b ↔ a = swapBit0 j b :=
  ⟨fun h => by rw [← h, swapBit0_invol], fun h => by rw [h, swapBit0_invol]⟩

theorem swap0_oneHot_zero {J : Nat} (j : Fin (J + 1)) :
    swap0 j (oneHotVec 0) = oneHotVec j := by
  funext i
  simp only [swap0, oneHotVec]
  by_cases hj0 : j = 0
  · subst hj0; by_cases hi0 : i = 0 <;> simp [hi0]
  · by_cases hi0 : i = 0 <;> by_cases hij : i = j <;> simp [hi0, hij, hj0, Ne.symm hj0]

theorem swap0_oneHot_self {J : Nat} (j : Fin (J + 1)) :
    swap0 j (oneHotVec j) = oneHotVec 0 := by
  funext i
  simp only [swap0, oneHotVec]
  by_cases hj0 : j = 0
  · subst hj0; by_cases hi0 : i = 0 <;> simp [hi0]
  · by_cases hi0 : i = 0 <;> by_cases hij : i = j <;> simp [hi0, hij, hj0, Ne.symm hj0]

theorem swap0_oneHot_other {J : Nat} {j k : Fin (J + 1)} (hk0 : k ≠ 0) (hkj : k ≠ j) :
    swap0 j (oneHotVec k) = oneHotVec k := by
  funext i
  simp only [swap0, oneHotVec]
  by_cases hi0 : i = 0 <;> by_cases hij : i = j <;>
    simp [hi0, hij, Ne.symm hk0, Ne.symm hkj]

theorem swapBit0_oneHot_zero {J : Nat} (j : Fin (J + 1)) :
    swapBit0 j (oneHotBasis 0) = oneHotBasis j := by
  simp [swapBit0, oneHotBasis, basisToPos_posToBasis_eq, swap0_oneHot_zero]

theorem swapBit0_oneHot_self {J : Nat} (j : Fin (J + 1)) :
    swapBit0 j (oneHotBasis j) = oneHotBasis 0 := by
  simp [swapBit0, oneHotBasis, basisToPos_posToBasis_eq, swap0_oneHot_self]

theorem swapBit0_oneHot_other {J : Nat} {j k : Fin (J + 1)} (hk0 : k ≠ 0) (hkj : k ≠ j) :
    swapBit0 j (oneHotBasis k) = oneHotBasis k := by
  simp [swapBit0, oneHotBasis, basisToPos_posToBasis_eq, swap0_oneHot_other hk0 hkj]

theorem isOneHot_swap0_iff {J : Nat} (j : Fin (J + 1)) (p : PosReg J) :
    IsOneHot (swap0 j p) ↔ IsOneHot p := by
  have fwd : ∀ q, IsOneHot q → IsOneHot (swap0 j q) := by
    rintro q ⟨k, rfl⟩
    by_cases hk0 : k = 0
    · subst hk0; exact ⟨j, swap0_oneHot_zero j⟩
    · by_cases hkj : k = j
      · rw [hkj]; exact ⟨0, swap0_oneHot_self j⟩
      · exact ⟨k, swap0_oneHot_other hk0 hkj⟩
  refine ⟨fun h => ?_, fwd p⟩
  have h2 := fwd (swap0 j p) h
  rwa [swap0_invol] at h2

theorem isOneHotB_swapBit0_iff {J : Nat} (j : Fin (J + 1)) (b : Basis (posPorts J)) :
    IsOneHotB (swapBit0 j b) ↔ IsOneHotB b := by
  simp only [IsOneHotB, swapBit0, basisToPos_posToBasis_eq, isOneHot_swap0_iff]

/-! ## One-hot state vectors and sectors -/

section State
variable {K : Type} [Lean.Grind.CommRing K] {J : Nat} {data : Ports}

/-- A state vector `v : Vec K (posPorts J ++ data)` lies in the one-hot subspace
iff every non-one-hot position component is zero. -/
def InOneHot (v : Vec K (posPorts J ++ data)) : Prop :=
  ∀ p d, ¬ IsOneHotB p → v (Basis.append p d) () = 0

/-- The unnormalized data vector in position slot `k` (`k = 0` running, `k > 0` waiting). -/
def sector (v : Vec K (posPorts J ++ data)) (k : Fin (J + 1)) : Vec K data :=
  fun d u => v (Basis.append (oneHotBasis k) d) u

omit [Lean.Grind.CommRing K] in
@[ext] theorem vec_ext {v w : Vec K data} (h : ∀ d, v d () = w d ()) : v = w := by
  ext d u; cases u; exact h d

omit [Lean.Grind.CommRing K] in
theorem sector_apply (v : Vec K (posPorts J ++ data)) (k : Fin (J + 1)) (d : Basis data) :
    sector v k d () = v (Basis.append (oneHotBasis k) d) () := rfl

/-- Initial state with `v₀` in the running mode `|0⟩_pos` and all wait sites empty. -/
def initRun (v₀ : Vec K data) : Vec K (posPorts J ++ data) :=
  Mat.ket (oneHotBasis 0) ⊗ₖ v₀

theorem initRun_inOneHot (v₀ : Vec K data) : InOneHot (J := J) (initRun v₀) := by
  intro p d hp
  have hu : () = Basis.append (xs := []) (ys := []) () () := rfl
  rw [hu]
  simp only [initRun, Mat.kron_apply_append, Mat.ket_apply]
  have hne : p ≠ oneHotBasis 0 := fun e => hp (e ▸ isOneHotB_oneHotBasis 0)
  simp [hne]

@[simp] theorem sector_initRun_zero (v₀ : Vec K data) :
    sector (initRun (J := J) v₀) 0 = v₀ := by
  ext d
  have hu : () = Basis.append (xs := []) (ys := []) () () := rfl
  rw [sector_apply, initRun, hu, Mat.kron_apply_append, Mat.ket_apply]
  simp

theorem sector_initRun_wait (v₀ : Vec K data) {k : Fin (J + 1)} (hk : k ≠ 0) :
    sector (initRun (J := J) v₀) k = Mat.zero := by
  ext d
  have hu : () = Basis.append (xs := []) (ys := []) () () := rfl
  rw [sector_apply, initRun, hu, Mat.kron_apply_append, Mat.ket_apply, Mat.zero_apply]
  have hne : oneHotBasis (J := J) k ≠ oneHotBasis 0 := fun e => hk (oneHotBasis_injective e)
  simp [hne]

/-- Project onto the pending sector `p₀ = 0` (end-of-round measurement outcome `0`). -/
def pendingMat : Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  Mat.diag (fun pd => if getBit (Basis.split pd).1 0 = 0 then 1 else 0)

/-- Apply the pending projection `p₀ = 0` to a state vector. -/
def projPending (v : Vec K (posPorts J ++ data)) : Vec K (posPorts J ++ data) :=
  pendingMat ⬝ v

theorem projPending_apply (v : Vec K (posPorts J ++ data)) (p : Basis (posPorts J))
    (d : Basis data) :
    projPending v (Basis.append p d) () =
      if getBit p 0 = 0 then v (Basis.append p d) () else 0 := by
  simp only [projPending, pendingMat, Mat.mul_apply, Mat.diag_apply]
  have e : ∀ x : Basis (posPorts J ++ data),
      (if x = Basis.append p d then
        (if getBit (Basis.split x).1 0 = 0 then (1 : K) else 0) else 0) * v x () =
      if x = Basis.append p d then
        (if getBit p 0 = 0 then v (Basis.append p d) () else 0) else 0 := by
    intro x
    by_cases h : x = Basis.append p d
    · subst h; simp only [Basis.split_append, ite_true]; split <;> simp
    · simp [h]
  rw [bsum_congr e, bsum_ite_eq]

theorem projPending_inOneHot {v : Vec K (posPorts J ++ data)} (hv : InOneHot v) :
    InOneHot (projPending v) := by
  intro p d hp
  rw [projPending_apply]
  split
  · exact hv p d hp
  · rfl

@[simp] theorem sector_projPending_zero (v : Vec K (posPorts J ++ data)) :
    sector (projPending v) 0 = Mat.zero := by
  ext d
  rw [sector_apply, projPending_apply, getBit_oneHotBasis]
  simp

theorem sector_projPending_wait (v : Vec K (posPorts J ++ data)) {k : Fin (J + 1)} (hk : k ≠ 0) :
    sector (projPending v) k = sector v k := by
  ext d
  rw [sector_apply, projPending_apply, getBit_oneHotBasis]
  simp [Ne.symm hk, sector_apply]

end State

/-! ## Guard projectors, controlled gates (`G^g`), and wait SWAPs (`wait_j^g`) -/

section Ops
variable {K : Type} [Lean.Grind.CommRing K] {J : Nat} {data : Ports}

/-- Guard projector `P_g` on `data`. -/
def guardProj (g : Basis data → Bool) : Mat K data data :=
  Mat.diag (fun d => if g d then 1 else 0)

/-- Complementary guard projector `I - P_g` on `data`. -/
def guardNotProj (g : Basis data → Bool) : Mat K data data :=
  Mat.diag (fun d => if g d then 0 else 1)

theorem guardProj_add_guardNotProj (g : Basis data → Bool) :
    guardProj (K := K) g + guardNotProj g = Mat.id data := by
  unfold guardProj guardNotProj
  rw [Mat.diag_add, ← Mat.diag_one]
  refine Mat.diag_congr fun d => ?_
  cases g d <;> simp

theorem guardNotProj_eq_sub (g : Basis data → Bool) :
    guardNotProj (K := K) g = Mat.id data + (-1 : K) •ₘ guardProj g := by
  ext y x
  simp only [guardNotProj, guardProj, Mat.add_apply, Mat.smul_apply, Mat.id_apply, Mat.diag_apply]
  by_cases h : x = y
  · subst h; cases g x <;> simp <;> grind
  · have h' : y ≠ x := fun e => h e.symm
    simp [h, h']

@[simp] theorem guardProj_mul_guardProj (g : Basis data → Bool) :
    guardProj (K := K) g ⬝ guardProj g = guardProj g := by
  unfold guardProj
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun d => ?_
  cases g d <;> simp

@[simp] theorem guardProj_mul_guardNotProj (g : Basis data → Bool) :
    guardProj (K := K) g ⬝ guardNotProj g = Mat.zero := by
  unfold guardProj guardNotProj
  rw [Mat.diag_mul_diag, ← Mat.diag_zero]
  refine Mat.diag_congr fun d => ?_
  cases g d <;> simp

@[simp] theorem guardNotProj_mul_guardProj (g : Basis data → Bool) :
    guardNotProj (K := K) g ⬝ guardProj g = Mat.zero := by
  unfold guardProj guardNotProj
  rw [Mat.diag_mul_diag, ← Mat.diag_zero]
  refine Mat.diag_congr fun d => ?_
  cases g d <;> simp

@[simp] theorem guardNotProj_mul_guardNotProj (g : Basis data → Bool) :
    guardNotProj (K := K) g ⬝ guardNotProj g = guardNotProj g := by
  unfold guardNotProj
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun d => ?_
  cases g d <;> simp

theorem guardProj_mul_apply (g : Basis data → Bool) (v : Vec K data) (d : Basis data) :
    (guardProj g ⬝ v) d () = if g d then v d () else 0 := by
  simp only [guardProj, Mat.mul_apply, Mat.diag_apply]
  have e : ∀ x : Basis data,
      (if x = d then (if g x then (1 : K) else 0) else 0) * v x () =
      if x = d then (if g d then v d () else 0) else 0 := by
    intro x; by_cases h : x = d
    · subst h; cases g x <;> simp
    · simp [h]
  rw [bsum_congr e, bsum_ite_eq]

theorem guardNotProj_mul_apply (g : Basis data → Bool) (v : Vec K data) (d : Basis data) :
    (guardNotProj g ⬝ v) d () = if g d then 0 else v d () := by
  simp only [guardNotProj, Mat.mul_apply, Mat.diag_apply]
  have e : ∀ x : Basis data,
      (if x = d then (if g x then (0 : K) else 1) else 0) * v x () =
      if x = d then (if g d then 0 else v d ()) else 0 := by
    intro x; by_cases h : x = d
    · subst h; cases g x <;> simp
    · simp [h]
  rw [bsum_congr e, bsum_ite_eq]

/-- Gate `G` respects guard `g` when `G` never mixes `g = true` and `g = false` sectors
(true whenever `g` lives on wires disjoint from `G`'s target wires). -/
def RespectsGuard (G : Mat K data data) (g : Basis data → Bool) : Prop :=
  ∀ d' d, g d' ≠ g d → G d' d = 0

/-- Guarded version of `G`: applies `G` when `g = true`, identity when `g = false`. -/
def guardGate (G : Mat K data data) (g : Basis data → Bool) : Mat K data data :=
  fun d' d =>
    if g d = true ∧ g d' = true then G d' d
    else if g d = false ∧ d' = d then 1 else 0

/-- Gate `G` respects `g` and fixes the `g = false` sector pointwise (`GuardFixed G g`). -/
def GuardFixed (G : Mat K data data) (g : Basis data → Bool) : Prop :=
  (∀ d' d, g d = false → G d' d = if d' = d then 1 else 0) ∧
  (∀ d' d, g d = true → g d' = false → G d' d = 0)

theorem guardGate_guardFixed (G : Mat K data data) (g : Basis data → Bool) :
    GuardFixed (guardGate G g) g := by
  constructor
  · intro d' d hd
    simp only [guardGate, hd, Bool.false_eq_true, false_and, ite_false, true_and]
  · intro d' d hd hd'
    simp [guardGate, hd, hd']

theorem guardFixed_mul_offGuard (G : Mat K data data) (g : Basis data → Bool)
    (hG : GuardFixed G g) (v : Vec K data) (hv : guardProj g ⬝ v = Mat.zero) :
    G ⬝ v = v := by
  have hv0 : ∀ x, g x = true → v x () = 0 := by
    intro x hx
    have h := congrArg (fun m : Vec K data => m x ()) hv
    rw [guardProj_mul_apply, hx] at h
    simpa using h
  ext d'
  rw [Mat.mul_apply]
  have e : ∀ x, G d' x * v x () = if x = d' then v d' () else 0 := by
    intro x
    by_cases hx : g x = true
    · rw [hv0 x hx, K_mul_zero]
      by_cases hxd : x = d'
      · subst hxd; simp [hv0 x hx]
      · simp [hxd]
    · have hxf : g x = false := Bool.eq_false_iff.mpr hx
      rw [hG.1 d' x hxf]
      by_cases hxd : x = d'
      · subst hxd; simp
      · have hdx : d' ≠ x := fun e => hxd e.symm
        simp [hxd, hdx]
  rw [bsum_congr e, bsum_ite_eq]

/-- Gate `G` controlled ONLY on the running position bit `p₀ = 1`. -/
def ctrlRun (G : Mat K data data) : Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  fun p'd' pd =>
    let (p', d') := Basis.split p'd'
    let (p, d) := Basis.split pd
    if p' = p then
      if getBit p 0 = 1 then G d' d
      else if d' = d then 1 else 0
    else 0

/-- Gate `G` controlled on `p₀ = 1` AND guard `g` (`G^g`). -/
def ctrlGate (G : Mat K data data) (g : Basis data → Bool) :
    Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  ctrlRun (guardGate G g)

theorem ctrlRun_apply (G : Mat K data data) (p' p : Basis (posPorts J)) (d' d : Basis data) :
    ctrlRun G (Basis.append p' d') (Basis.append p d) =
      if p' = p then (if getBit p 0 = 1 then G d' d else if d' = d then 1 else 0) else 0 := by
  simp [ctrlRun]

theorem ctrlRun_mul_apply (G : Mat K data data) (v : Vec K (posPorts J ++ data))
    (p : Basis (posPorts J)) (d' : Basis data) :
    (ctrlRun G ⬝ v) (Basis.append p d') () =
      if getBit p 0 = 1 then bsum data (fun d => G d' d * v (Basis.append p d) ())
      else v (Basis.append p d') () := by
  rw [Mat.mul_apply, bsum_append]
  have e : ∀ q : Basis (posPorts J),
      bsum data (fun d => ctrlRun G (Basis.append p d') (Basis.append q d) * v (Basis.append q d) ()) =
      if q = p then
        (if getBit p 0 = 1 then bsum data (fun d => G d' d * v (Basis.append p d) ())
         else v (Basis.append p d') ())
      else 0 := by
    intro q
    by_cases hqp : q = p
    · subst hqp
      simp only [ctrlRun_apply, ite_true]
      by_cases hbit : getBit q 0 = 1
      · simp [hbit]
      · simp only [hbit, ite_false]
        have ed : ∀ d : Basis data,
            (if d' = d then (1 : K) else 0) * v (Basis.append q d) () =
            if d = d' then v (Basis.append q d') () else 0 := by
          intro d; by_cases hd : d = d'
          · subst hd; simp
          · have hd' : d' ≠ d := fun e => hd e.symm; simp [hd, hd']
        rw [bsum_congr ed, bsum_ite_eq]
    · have hpq : p ≠ q := fun e => hqp e.symm
      simp [ctrlRun_apply, hqp, hpq]
  rw [bsum_congr e, bsum_ite_eq]

theorem ctrlRun_preserves_oneHot (G : Mat K data data) {v : Vec K (posPorts J ++ data)}
    (hv : InOneHot v) : InOneHot (ctrlRun G ⬝ v) := by
  intro p d' hp
  rw [ctrlRun_mul_apply]
  split
  · have e : ∀ d, G d' d * v (Basis.append p d) () = 0 := fun d => by
      rw [hv p d hp, K_mul_zero]
    rw [bsum_congr e, bsum_zero]
  · exact hv p d' hp

theorem ctrlGate_preserves_oneHot (G : Mat K data data) (g : Basis data → Bool)
    {v : Vec K (posPorts J ++ data)} (hv : InOneHot v) :
    InOneHot (ctrlGate G g ⬝ v) :=
  ctrlRun_preserves_oneHot (guardGate G g) hv

@[simp] theorem sector_ctrlRun_zero (G : Mat K data data) (v : Vec K (posPorts J ++ data)) :
    sector (ctrlRun G ⬝ v) 0 = G ⬝ sector v 0 := by
  ext d'
  rw [sector_apply, ctrlRun_mul_apply, getBit_oneHotBasis]
  simp [Mat.mul_apply, sector_apply]

theorem sector_ctrlRun_wait (G : Mat K data data) (v : Vec K (posPorts J ++ data))
    {k : Fin (J + 1)} (hk : k ≠ 0) :
    sector (ctrlRun G ⬝ v) k = sector v k := by
  ext d'
  rw [sector_apply, ctrlRun_mul_apply, getBit_oneHotBasis]
  simp [Ne.symm hk, sector_apply]

theorem sector_ctrlGate_zero (G : Mat K data data) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) :
    sector (ctrlGate G g ⬝ v) 0 = guardGate G g ⬝ sector v 0 :=
  sector_ctrlRun_zero (guardGate G g) v

theorem sector_ctrlGate_wait (G : Mat K data data) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) {k : Fin (J + 1)} (hk : k ≠ 0) :
    sector (ctrlGate G g ⬝ v) k = sector v k :=
  sector_ctrlRun_wait (guardGate G g) v hk

/-- Wait permutation: swap `p₀` and `p_j` iff `g d = true` (no condition on `p₀`). -/
def waitPerm {J : Nat} {data : Ports} (j : Fin (J + 1)) (g : Basis data → Bool)
    (pd : Basis (posPorts J ++ data)) : Basis (posPorts J ++ data) :=
  let (p, d) := Basis.split pd
  if g d then Basis.append (swapBit0 j p) d else pd

theorem waitPerm_invol {J : Nat} {data : Ports} (j : Fin (J + 1)) (g : Basis data → Bool)
    (pd : Basis (posPorts J ++ data)) :
    waitPerm j g (waitPerm j g pd) = pd := by
  rw [← Basis.append_split pd]
  simp only [waitPerm, Basis.split_append]
  cases hg : g (Basis.split pd).2
  · simp [hg]
  · simp [hg, swapBit0_invol]

/-- Wait instruction `wait_j^g`: `SWAP(p₀, p_j)` controlled on `g` without `p₀ = 1`. -/
def waitGate (j : Fin (J + 1)) (g : Basis data → Bool) :
    Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  Mat.ofFun (waitPerm j g)

theorem waitGate_mul_apply (j : Fin (J + 1)) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) (p : Basis (posPorts J)) (d : Basis data) :
    (waitGate j g ⬝ v) (Basis.append p d) () =
      if g d then v (Basis.append (swapBit0 j p) d) ()
      else v (Basis.append p d) () := by
  unfold waitGate
  have hiff : ∀ x y : Basis (posPorts J ++ data),
      waitPerm j g x = y ↔ x = waitPerm j g y := fun x y =>
    ⟨fun e => by rw [← e, waitPerm_invol], fun e => by rw [e, waitPerm_invol]⟩
  rw [Mat.ofFun_mul_apply _ _ hiff v (Basis.append p d) ()]
  simp only [waitPerm, Basis.split_append]
  cases g d <;> simp

theorem waitGate_preserves_oneHot (j : Fin (J + 1)) (g : Basis data → Bool)
    {v : Vec K (posPorts J ++ data)} (hv : InOneHot v) :
    InOneHot (waitGate j g ⬝ v) := by
  intro p d hp
  rw [waitGate_mul_apply]
  cases g d
  · simp [hv p d hp]
  · simp only [ite_true]
    exact hv (swapBit0 j p) d (fun h => hp ((isOneHotB_swapBit0_iff j p).mp h))

/-- Any waiting slot `k ≠ 0, j` is completely untouched by `waitGate j g`. -/
theorem sector_waitGate_other (j : Fin (J + 1)) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) {k : Fin (J + 1)} (hk0 : k ≠ 0) (hkj : k ≠ j) :
    sector (waitGate j g ⬝ v) k = sector v k := by
  ext d
  rw [sector_apply, waitGate_mul_apply, swapBit0_oneHot_other hk0 hkj]
  cases g d <;> rfl

/-- Active slot `p₀` right after `waitGate j g` (`j ≠ 0`):
`a_out = (I - P_g) a_in + P_g w_in`. -/
theorem sector_waitGate_zero {j : Fin (J + 1)} (_hj : j ≠ 0) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) :
    sector (waitGate j g ⬝ v) 0 =
      guardNotProj g ⬝ sector v 0 + guardProj g ⬝ sector v j := by
  ext d
  rw [sector_apply, waitGate_mul_apply, swapBit0_oneHot_zero, Mat.add_apply,
    guardNotProj_mul_apply, guardProj_mul_apply, sector_apply, sector_apply]
  cases g d <;> simp

/-- Wait slot `p_j` right after `waitGate j g` (`j ≠ 0`):
`w_out = P_g a_in + (I - P_g) w_in`. -/
theorem sector_waitGate_site {j : Fin (J + 1)} (_hj : j ≠ 0) (g : Basis data → Bool)
    (v : Vec K (posPorts J ++ data)) :
    sector (waitGate j g ⬝ v) j =
      guardProj g ⬝ sector v 0 + guardNotProj g ⬝ sector v j := by
  ext d
  rw [sector_apply, waitGate_mul_apply, swapBit0_oneHot_self, Mat.add_apply,
    guardProj_mul_apply, guardNotProj_mul_apply, sector_apply, sector_apply]
  cases g d <;> simp

end Ops

/-! ## Unitarity of `ctrlRun`, `ctrlGate`, and `waitGate` -/

section Unitary
variable {K : Type} [Scalar K] {J : Nat} {data : Ports}

theorem guardGate_unitary {G : Mat K data data} {g : Basis data → Bool}
    (hG : G.Unitary) (hR : RespectsGuard G g) : (guardGate G g).Unitary := by
  have hRG : ∀ d' d, g d' ≠ g d → G† d' d = 0 := by
    intro d' d hneq
    simp only [Mat.adj_apply]
    rw [hR d d' (Ne.symm hneq), star_zero]
  refine ⟨?_, ?_⟩
  · unfold Mat.Isometry
    ext x' x
    rw [Mat.mul_apply, Mat.id_apply]
    by_cases hx : g x = true <;> by_cases hx' : g x' = true
    · have e : ∀ y : Basis data,
          (guardGate G g)† x' y * guardGate G g y x =
          G† x' y * G y x := by
        intro y
        by_cases hy : g y = true
        · simp [Mat.adj_apply, guardGate, hx, hx', hy]
        · have hyf : g y = false := Bool.eq_false_iff.mpr hy
          have h1 : G y x = 0 := hR y x (by simp [hx, hyf])
          have h2 : (guardGate G g) y x = 0 := by simp [guardGate, hx, hyf]
          rw [h1, h2, K_mul_zero, K_mul_zero]
      rw [bsum_congr e, ← Mat.mul_apply, hG.1, Mat.id_apply]
    · have hxf : g x' = false := Bool.eq_false_iff.mpr hx'
      have hxne : x' ≠ x := fun e => by rw [e, hx] at hxf; contradiction
      have e : ∀ y, (guardGate G g)† x' y * guardGate G g y x = 0 := by
        intro y
        by_cases hy : g y = true
        · have hyx' : y ≠ x' := fun e => by rw [e, hxf] at hy; contradiction
          simp [Mat.adj_apply, guardGate, hxf, hy, hyx']
        · have hyf : g y = false := Bool.eq_false_iff.mpr hy
          simp [guardGate, hx, hyf]
      rw [bsum_congr e, bsum_zero]
      simp [hxne]
    · have hxf : g x = false := Bool.eq_false_iff.mpr hx
      have hxne : x' ≠ x := fun e => by rw [e, hxf] at hx'; contradiction
      have e : ∀ y, (guardGate G g)† x' y * guardGate G g y x = 0 := by
        intro y
        by_cases hy : g y = true
        · have hyx : y ≠ x := fun e => by rw [e, hxf] at hy; contradiction
          simp [guardGate, hxf, hy, hyx]
        · have hyf : g y = false := Bool.eq_false_iff.mpr hy
          simp [Mat.adj_apply, guardGate, hx', hyf]
      rw [bsum_congr e, bsum_zero]
      simp [hxne]
    · have hxf : g x = false := Bool.eq_false_iff.mpr hx
      have hx'f : g x' = false := Bool.eq_false_iff.mpr hx'
      have e : ∀ y, (guardGate G g)† x' y * guardGate G g y x =
          if y = x then (if y = x' then (1 : K) else 0) else 0 := by
        intro y
        simp only [Mat.adj_apply, guardGate, hxf, hx'f, Bool.false_eq_true, false_and, ite_false,
          true_and]
        by_cases hyx : y = x
        · subst hyx
          by_cases hyx' : y = x'
          · subst hyx'; simp
          · simp [hyx']
        · simp [hyx]
      rw [bsum_congr e, bsum_ite_eq]
      by_cases hxx' : x = x'
      · subst hxx'; simp
      · have hx'x : x' ≠ x := fun e => hxx' e.symm; simp [hxx', hx'x]
  · ext y' y
    rw [Mat.mul_apply, Mat.id_apply]
    by_cases hy : g y = true <;> by_cases hy' : g y' = true
    · have e : ∀ x : Basis data,
          guardGate G g y' x * (guardGate G g)† x y = G y' x * G† x y := by
        intro x
        by_cases hx : g x = true
        · simp [Mat.adj_apply, guardGate, hy, hy', hx]
        · have hxf : g x = false := Bool.eq_false_iff.mpr hx
          have hxy : x ≠ y := fun e => by rw [e, hy] at hxf; contradiction
          have h1 : G† x y = 0 := hRG x y (by simp [hy, hxf])
          have h2 : (guardGate G g)† x y = 0 := by
            simp [Mat.adj_apply, guardGate, hy, hxf, hxy.symm]
          rw [h1, h2, K_mul_zero, K_mul_zero]
      rw [bsum_congr e, ← Mat.mul_apply, hG.2, Mat.id_apply]
    · have hyf : g y' = false := Bool.eq_false_iff.mpr hy'
      have hyne : y' ≠ y := fun e => by rw [e, hy] at hyf; contradiction
      have e : ∀ x, guardGate G g y' x * (guardGate G g)† x y = 0 := by
        intro x
        by_cases hx : g x = true
        · simp [guardGate, hyf, hx]
        · have hxf : g x = false := Bool.eq_false_iff.mpr hx
          have hyx : y ≠ x := fun e => by rw [e, hxf] at hy; contradiction
          simp [Mat.adj_apply, guardGate, hy, hxf, hyx]
      rw [bsum_congr e, bsum_zero]
      simp [hyne]
    · have hyf : g y = false := Bool.eq_false_iff.mpr hy
      have hyne : y' ≠ y := fun e => by rw [e, hyf] at hy'; contradiction
      have e : ∀ x, guardGate G g y' x * (guardGate G g)† x y = 0 := by
        intro x
        by_cases hx : g x = true
        · have hyx : y ≠ x := fun e => by rw [← e, hyf] at hx; contradiction
          simp [Mat.adj_apply, guardGate, hyf, hx, hyx]
        · have hxf : g x = false := Bool.eq_false_iff.mpr hx
          have hy'x : y' ≠ x := fun e => by rw [← e, hy'] at hxf; contradiction
          simp [guardGate, hy', hxf, hy'x]
      rw [bsum_congr e, bsum_zero]
      simp [hyne]
    · have hyf : g y = false := Bool.eq_false_iff.mpr hy
      have hy'f : g y' = false := Bool.eq_false_iff.mpr hy'
      have e : ∀ x, guardGate G g y' x * (guardGate G g)† x y =
          if x = y then (if y' = x then (1 : K) else 0) else 0 := by
        intro x
        by_cases hxy : x = y
        · subst hxy
          by_cases hy'x : y' = x
          · subst hy'x; simp [Mat.adj_apply, guardGate, hyf]
          · simp [Mat.adj_apply, guardGate, hyf, hy'f, hy'x]
        · have hyx : y ≠ x := fun e => hxy e.symm
          simp [Mat.adj_apply, guardGate, hyf, hy'f, hxy, hyx]
      rw [bsum_congr e, bsum_ite_eq]

theorem ctrlRun_unitary {G : Mat K data data} (hG : G.Unitary) :
    (ctrlRun (J := J) G).Unitary := by
  have h1 : ∀ (p' p : Basis (posPorts J)) (d' d : Basis data),
      ((ctrlRun G)† ⬝ ctrlRun G) (Basis.append p' d') (Basis.append p d) =
        Mat.id (posPorts J ++ data) (Basis.append p' d') (Basis.append p d) := by
    intro p' p d' d
    rw [Mat.mul_apply, bsum_append]
    simp only [Mat.id_apply, Basis.append_inj]
    by_cases hpp : p' = p
    · subst hpp
      have e : ∀ q : Basis (posPorts J),
          bsum data (fun e => (ctrlRun G)† (Basis.append p' d') (Basis.append q e) *
            ctrlRun G (Basis.append q e) (Basis.append p' d)) =
          if q = p' then (if d' = d then (1 : K) else 0) else 0 := by
        intro q
        by_cases hqp : q = p'
        · subst hqp
          by_cases hbit : getBit q 0 = 1
          · have ed : ∀ e, (ctrlRun G)† (Basis.append q d') (Basis.append q e) *
                ctrlRun G (Basis.append q e) (Basis.append q d) = G† d' e * G e d := by
              intro e; simp [Mat.adj_apply, ctrlRun_apply, hbit]
            rw [bsum_congr ed, ← Mat.mul_apply, hG.1, Mat.id_apply]
            simp
          · have ed : ∀ e, (ctrlRun G)† (Basis.append q d') (Basis.append q e) *
                ctrlRun G (Basis.append q e) (Basis.append q d) =
                if e = d then (if d' = e then (1 : K) else 0) else 0 := by
              intro e
              simp only [Mat.adj_apply, ctrlRun_apply, ite_true, hbit, ite_false]
              by_cases hed : e = d
              · subst hed
                by_cases hd' : d' = e
                · subst hd'; simp
                · have hed' : e ≠ d' := fun h => hd' h.symm; simp [hd', hed']
              · simp [hed]
            rw [bsum_congr ed, bsum_ite_eq]
            simp
        · have hpq : p' ≠ q := fun e => hqp e.symm
          have ed : ∀ e, (ctrlRun G)† (Basis.append p' d') (Basis.append q e) *
              ctrlRun G (Basis.append q e) (Basis.append p' d) = 0 := by
            intro e; simp [Mat.adj_apply, ctrlRun_apply, hqp]
          rw [bsum_congr ed, bsum_zero]
          simp [hqp]
      rw [bsum_congr e, bsum_ite_eq]
      simp
    · have e : ∀ q : Basis (posPorts J),
          bsum data (fun e => (ctrlRun G)† (Basis.append p' d') (Basis.append q e) *
            ctrlRun G (Basis.append q e) (Basis.append p d)) = 0 := by
        intro q
        by_cases hqp : q = p
        · subst hqp
          have ed : ∀ e, (ctrlRun G)† (Basis.append p' d') (Basis.append q e) *
              ctrlRun G (Basis.append q e) (Basis.append q d) = 0 := by
            intro e; simp [Mat.adj_apply, ctrlRun_apply, Ne.symm hpp]
          rw [bsum_congr ed, bsum_zero]
        · have ed : ∀ e, (ctrlRun G)† (Basis.append p' d') (Basis.append q e) *
              ctrlRun G (Basis.append q e) (Basis.append p d) = 0 := by
            intro e; simp [ctrlRun_apply, hqp]
          rw [bsum_congr ed, bsum_zero]
      rw [bsum_congr e, bsum_zero]
      simp [hpp]
  have h2 : ∀ (p' p : Basis (posPorts J)) (d' d : Basis data),
      (ctrlRun G ⬝ (ctrlRun G)†) (Basis.append p' d') (Basis.append p d) =
        Mat.id (posPorts J ++ data) (Basis.append p' d') (Basis.append p d) := by
    intro p' p d' d
    rw [Mat.mul_apply, bsum_append]
    simp only [Mat.id_apply, Basis.append_inj]
    by_cases hpp : p' = p
    · subst hpp
      have e : ∀ q : Basis (posPorts J),
          bsum data (fun e => ctrlRun G (Basis.append p' d') (Basis.append q e) *
            (ctrlRun G)† (Basis.append q e) (Basis.append p' d)) =
          if q = p' then (if d' = d then (1 : K) else 0) else 0 := by
        intro q
        by_cases hqp : q = p'
        · subst hqp
          by_cases hbit : getBit q 0 = 1
          · have ed : ∀ e, ctrlRun G (Basis.append q d') (Basis.append q e) *
                (ctrlRun G)† (Basis.append q e) (Basis.append q d) = G d' e * G† e d := by
              intro e; simp [Mat.adj_apply, ctrlRun_apply, hbit]
            rw [bsum_congr ed, ← Mat.mul_apply, hG.2, Mat.id_apply]
            simp
          · have ed : ∀ e, ctrlRun G (Basis.append q d') (Basis.append q e) *
                (ctrlRun G)† (Basis.append q e) (Basis.append q d) =
                if e = d then (if d' = e then (1 : K) else 0) else 0 := by
              intro e
              simp only [Mat.adj_apply, ctrlRun_apply, ite_true, hbit, ite_false]
              by_cases hed : e = d
              · subst hed; by_cases hd' : d' = e <;> simp [hd']
              · have hde : d ≠ e := fun h => hed h.symm; simp [hed, hde]
            rw [bsum_congr ed, bsum_ite_eq]
            simp
        · have hpq : p' ≠ q := fun e => hqp e.symm
          have ed : ∀ e, ctrlRun G (Basis.append p' d') (Basis.append q e) *
              (ctrlRun G)† (Basis.append q e) (Basis.append p' d) = 0 := by
            intro e; simp [Mat.adj_apply, ctrlRun_apply, hpq]
          rw [bsum_congr ed, bsum_zero]
          simp [hqp]
      rw [bsum_congr e, bsum_ite_eq]
      simp
    · have e : ∀ q : Basis (posPorts J),
          bsum data (fun e => ctrlRun G (Basis.append p' d') (Basis.append q e) *
            (ctrlRun G)† (Basis.append q e) (Basis.append p d)) = 0 := by
        intro q
        by_cases hqp : q = p
        · subst hqp
          have ed : ∀ e, ctrlRun G (Basis.append p' d') (Basis.append q e) *
              (ctrlRun G)† (Basis.append q e) (Basis.append q d) = 0 := by
            intro e; simp [ctrlRun_apply, hpp]
          rw [bsum_congr ed, bsum_zero]
        · have hpq : p ≠ q := fun e => hqp e.symm
          have ed : ∀ e, ctrlRun G (Basis.append p' d') (Basis.append q e) *
              (ctrlRun G)† (Basis.append q e) (Basis.append p d) = 0 := by
            intro e; simp [Mat.adj_apply, ctrlRun_apply, hpq]
          rw [bsum_congr ed, bsum_zero]
      rw [bsum_congr e, bsum_zero]
      simp [hpp]
  refine ⟨?_, ?_⟩
  · unfold Mat.Isometry
    ext x' x
    rw [← Basis.append_split x', ← Basis.append_split x]
    exact h1 _ _ _ _
  · ext y' y
    rw [← Basis.append_split y', ← Basis.append_split y]
    exact h2 _ _ _ _

theorem ctrlGate_unitary {G : Mat K data data} {g : Basis data → Bool}
    (hG : G.Unitary) (hR : RespectsGuard G g) :
    (ctrlGate (J := J) G g).Unitary :=
  ctrlRun_unitary (guardGate_unitary hG hR)

theorem waitGate_unitary (j : Fin (J + 1)) (g : Basis data → Bool) :
    (waitGate (K := K) (J := J) j g).Unitary :=
  Mat.Unitary.ofFun (waitPerm j g) (waitPerm j g) (waitPerm_invol j g) (waitPerm_invol j g)

end Unitary

/-! ## Multi-round SWAP-Clock Recurrence & Transfer Polynomial (`docs/operational-semantics.tex` §5.2) -/

section Recurrence
variable {K : Type} [Lean.Grind.CommRing K] {J : Nat} {data : Ports}

/-- Instructions in an unfolded clock list: an ordinary gate (with its controls included)
or a guarded wait at physical site `j ≠ 0`. -/
inductive ClockInstr (K : Type) [Lean.Grind.CommRing K] (J : Nat) (data : Ports) where
  | gate (G : Mat K data data)
  | wait (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)

namespace ClockInstr

/-- The physical matrix of an instruction on `posPorts J ++ data`. -/
def mat : ClockInstr K J data → Mat K (posPorts J ++ data) (posPorts J ++ data)
  | .gate G => ctrlRun G
  | .wait j _ g => waitGate j g

/-- Wait sites occurring in an instruction list. -/
def waitSites : List (ClockInstr K J data) → List (Fin (J + 1))
  | [] => []
  | .gate _ :: L => waitSites L
  | .wait j _ _ :: L => j :: waitSites L

@[simp] theorem waitSites_nil : waitSites (K := K) (J := J) (data := data) [] = [] := rfl
@[simp] theorem waitSites_gate (G : Mat K data data) (L : List (ClockInstr K J data)) :
    waitSites (.gate G :: L) = waitSites L := rfl
@[simp] theorem waitSites_wait (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)
    (L : List (ClockInstr K J data)) :
    waitSites (.wait j hj g :: L) = j :: waitSites L := rfl

theorem waitSites_append (L₁ L₂ : List (ClockInstr K J data)) :
    waitSites (L₁ ++ L₂) = waitSites L₁ ++ waitSites L₂ := by
  induction L₁ with
  | nil => rfl
  | cons x L₁ ih => cases x <;> simp [ih]

/-- Each wait site appears at most once in `L`. -/
def DistinctSites (L : List (ClockInstr K J data)) : Prop :=
  (waitSites L).Nodup

theorem distinctSites_cons_gate {G : Mat K data data} {L : List (ClockInstr K J data)}
    (h : DistinctSites L) : DistinctSites (.gate G :: L) := h

theorem distinctSites_tail {x : ClockInstr K J data} {L : List (ClockInstr K J data)}
    (h : DistinctSites (x :: L)) : DistinctSites L := by
  cases x
  · exact h
  · exact (List.nodup_cons.mp h).2

/-- Apply an instruction list in execution order (left-to-right). -/
def applyList : List (ClockInstr K J data) → Vec K (posPorts J ++ data) →
    Vec K (posPorts J ++ data)
  | [], v => v
  | instr :: rest, v => applyList rest (instr.mat ⬝ v)

theorem applyList_append (L₁ L₂ : List (ClockInstr K J data))
    (v : Vec K (posPorts J ++ data)) :
    applyList (L₁ ++ L₂) v = applyList L₂ (applyList L₁ v) := by
  induction L₁ generalizing v with
  | nil => rfl
  | cons instr L₁ ih => exact ih (instr.mat ⬝ v)

theorem applyList_preserves_oneHot (L : List (ClockInstr K J data))
    {v : Vec K (posPorts J ++ data)} (hv : InOneHot v) :
    InOneHot (applyList L v) := by
  induction L generalizing v with
  | nil => exact hv
  | cons instr L ih =>
    apply ih
    cases instr with
    | gate G => exact ctrlRun_preserves_oneHot G hv
    | wait j hj g => exact waitGate_preserves_oneHot j g hv

/-- Any wait slot `k ≠ 0` not occurring in `L` is completely untouched by `applyList L`. -/
theorem sector_applyList_untouched (L : List (ClockInstr K J data))
    (v : Vec K (posPorts J ++ data)) {k : Fin (J + 1)} (hk0 : k ≠ 0)
    (hkL : k ∉ waitSites L) :
    sector (applyList L v) k = sector v k := by
  induction L generalizing v with
  | nil => rfl
  | cons instr L ih =>
    cases instr with
    | gate G =>
      rw [applyList, ClockInstr.mat, ih (ctrlRun G ⬝ v) hkL, sector_ctrlRun_wait G v hk0]
    | wait j hj g =>
      simp only [waitSites_wait, List.mem_cons, not_or] at hkL
      rw [applyList, ClockInstr.mat, ih (waitGate j g ⬝ v) hkL.2,
        sector_waitGate_other j g v hk0 hkL.1]

/-- Entrance state at the start of round `r`: `initRun v₀` at `r = 0`,
and the pending projection `p₀ = 0` after round `r` at `r + 1`. -/
def roundEntrance (L : List (ClockInstr K J data)) (v₀ : Vec K data) :
    Nat → Vec K (posPorts J ++ data)
  | 0 => initRun v₀
  | r + 1 => projPending (applyList L (roundEntrance L v₀ r))

/-- State right after prefix `pref` in round `r`. -/
def stateAfter (L pref : List (ClockInstr K J data)) (v₀ : Vec K data) (r : Nat) :
    Vec K (posPorts J ++ data) :=
  applyList pref (roundEntrance L v₀ r)

/-- Unnormalized running-slot vector (`p₀ = 1`) right after prefix `pref` in round `r`. -/
def aAfter (L pref : List (ClockInstr K J data)) (v₀ : Vec K data) (r : Nat) : Vec K data :=
  sector (stateAfter L pref v₀ r) 0

/-- Complete returned vector in slot `p₀ = 1` at the end of round `r`. -/
def roundReturned (L : List (ClockInstr K J data)) (v₀ : Vec K data) (r : Nat) : Vec K data :=
  aAfter L L v₀ r

theorem roundEntrance_inOneHot (L : List (ClockInstr K J data)) (v₀ : Vec K data) (r : Nat) :
    InOneHot (roundEntrance L v₀ r) := by
  induction r with
  | zero => exact initRun_inOneHot v₀
  | succ r ih => exact projPending_inOneHot (applyList_preserves_oneHot L ih)

theorem stateAfter_inOneHot (L pref : List (ClockInstr K J data)) (v₀ : Vec K data) (r : Nat) :
    InOneHot (stateAfter L pref v₀ r) :=
  applyList_preserves_oneHot pref (roundEntrance_inOneHot L v₀ r)

/-- Ordinary-gate step equation: `aAfter L (p₁ ++ [.gate G]) v₀ r = G ⬝ aAfter L p₁ v₀ r`. -/
theorem aAfter_gate (L p₁ : List (ClockInstr K J data)) (G : Mat K data data)
    (v₀ : Vec K data) (r : Nat) :
    aAfter L (p₁ ++ [.gate G]) v₀ r = G ⬝ aAfter L p₁ v₀ r := by
  simp only [aAfter, stateAfter, applyList_append, applyList]
  exact sector_ctrlRun_zero G _

/-- **Fundamental SWAP-Clock Recurrence (`docs/operational-semantics.tex` §5.2)**:
for any splitting `L = p₁ ++ [.wait j hj g] ++ p₂` with `DistinctSites L`:
1. Wait slot `j` right after the wait holds `P a_in(r)` (`w_after(r) = P a_in(r)`),
2. Wait slot `j` at the end of round `r` still holds `P a_in(r)`,
3. Active slot at round `0` satisfies `a_out(0) = (I - P) a_in(0)` (since `a_in(-1) = 0`),
4. Active slot at round `r + 1` satisfies `a_out(r + 1) = (I - P) a_in(r + 1) + P a_in(r)`. -/
theorem swapClock_recurrence (L p₁ p₂ : List (ClockInstr K J data))
    (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)
    (hL : L = p₁ ++ [.wait j hj g] ++ p₂) (hNodup : DistinctSites L)
    (v₀ : Vec K data) :
    ∀ r : Nat,
      sector (stateAfter L (p₁ ++ [.wait j hj g]) v₀ r) j =
        guardProj g ⬝ aAfter L p₁ v₀ r ∧
      sector (stateAfter L L v₀ r) j =
        guardProj g ⬝ aAfter L p₁ v₀ r ∧
      (r = 0 → aAfter L (p₁ ++ [.wait j hj g]) v₀ 0 =
        guardNotProj g ⬝ aAfter L p₁ v₀ 0) ∧
      (∀ r', r = r' + 1 →
        aAfter L (p₁ ++ [.wait j hj g]) v₀ (r' + 1) =
          guardNotProj g ⬝ aAfter L p₁ v₀ (r' + 1) +
          guardProj g ⬝ aAfter L p₁ v₀ r') := by
  have hj_split : j ∉ waitSites p₁ ∧ j ∉ waitSites p₂ := by
    rw [hL, DistinctSites, List.append_assoc, waitSites_append] at hNodup
    simp only [List.singleton_append, waitSites_wait, List.nodup_append, List.nodup_cons,
      List.mem_cons] at hNodup
    obtain ⟨_, ⟨hjp2, _⟩, hdisj⟩ := hNodup
    have hjp1 : j ∉ waitSites p₁ := fun h => hdisj j h j (Or.inl rfl) rfl
    exact ⟨hjp1, hjp2⟩
  obtain ⟨hjp1, hjp2⟩ := hj_split
  intro r
  induction r with
  | zero =>
    have hw_before : sector (stateAfter L p₁ v₀ 0) j = Mat.zero := by
      rw [stateAfter, roundEntrance, sector_applyList_untouched p₁ _ hj hjp1,
        sector_initRun_wait v₀ hj]
    have hstep_a : aAfter L (p₁ ++ [.wait j hj g]) v₀ 0 =
        guardNotProj g ⬝ aAfter L p₁ v₀ 0 := by
      simp only [aAfter, stateAfter, applyList_append, applyList, ClockInstr.mat]
      rw [sector_waitGate_zero hj g]
      change guardNotProj g ⬝ aAfter L p₁ v₀ 0 +
          guardProj g ⬝ sector (stateAfter L p₁ v₀ 0) j = _
      rw [hw_before, Mat.mul_zero, Mat.add_zero]
      rfl
    have hstep_w : sector (stateAfter L (p₁ ++ [.wait j hj g]) v₀ 0) j =
        guardProj g ⬝ aAfter L p₁ v₀ 0 := by
      simp only [aAfter, stateAfter, applyList_append, applyList, ClockInstr.mat]
      rw [sector_waitGate_site hj g]
      change guardProj g ⬝ aAfter L p₁ v₀ 0 +
          guardNotProj g ⬝ sector (stateAfter L p₁ v₀ 0) j = _
      rw [hw_before, Mat.mul_zero, Mat.add_zero]
      rfl
    have hend_w : sector (stateAfter L L v₀ 0) j = guardProj g ⬝ aAfter L p₁ v₀ 0 := by
      rw [← hstep_w, stateAfter, stateAfter, hL, applyList_append]
      exact sector_applyList_untouched p₂ _ hj hjp2
    refine ⟨hstep_w, hend_w, fun _ => hstep_a, fun _ h => absurd h (Nat.zero_ne_add_one _)⟩
  | succ r ih =>
    have hw_ent : sector (roundEntrance L v₀ (r + 1)) j =
        guardProj g ⬝ aAfter L p₁ v₀ r := by
      rw [roundEntrance, sector_projPending_wait _ hj]
      exact ih.2.1
    have hw_before : sector (stateAfter L p₁ v₀ (r + 1)) j =
        guardProj g ⬝ aAfter L p₁ v₀ r := by
      rw [stateAfter, sector_applyList_untouched p₁ _ hj hjp1, hw_ent]
    have hstep_a : aAfter L (p₁ ++ [.wait j hj g]) v₀ (r + 1) =
        guardNotProj g ⬝ aAfter L p₁ v₀ (r + 1) + guardProj g ⬝ aAfter L p₁ v₀ r := by
      simp only [aAfter, stateAfter, applyList_append, applyList, ClockInstr.mat]
      rw [sector_waitGate_zero hj g]
      change guardNotProj g ⬝ aAfter L p₁ v₀ (r + 1) +
          guardProj g ⬝ sector (stateAfter L p₁ v₀ (r + 1)) j = _
      rw [hw_before, ← Mat.mul_assoc, guardProj_mul_guardProj]
      rfl
    have hstep_w : sector (stateAfter L (p₁ ++ [.wait j hj g]) v₀ (r + 1)) j =
        guardProj g ⬝ aAfter L p₁ v₀ (r + 1) := by
      simp only [aAfter, stateAfter, applyList_append, applyList, ClockInstr.mat]
      rw [sector_waitGate_site hj g]
      change guardProj g ⬝ aAfter L p₁ v₀ (r + 1) +
          guardNotProj g ⬝ sector (stateAfter L p₁ v₀ (r + 1)) j = _
      rw [hw_before, ← Mat.mul_assoc, guardNotProj_mul_guardProj,
        Mat.zero_mul, Mat.add_zero]
      rfl
    have hend_w : sector (stateAfter L L v₀ (r + 1)) j =
        guardProj g ⬝ aAfter L p₁ v₀ (r + 1) := by
      rw [← hstep_w, stateAfter, stateAfter, hL, applyList_append]
      exact sector_applyList_untouched p₂ _ hj hjp2
    refine ⟨hstep_w, hend_w, fun h => absurd h (Nat.add_one_ne_zero _), fun r' hr => ?_⟩
    cases hr
    exact hstep_a

/-! ## Formal transfer polynomial `U_L(z)` (`docs/operational-semantics.tex` §5.2) -/

/-- Matrix polynomial in formal indeterminate `z`: coefficient of `z^r`. -/
abbrev PolyMat (K : Type) (data : Ports) := Nat → Mat K data data

/-- Multiplication of matrix polynomials (Cauchy product). -/
def polyMul (A B : PolyMat K data) : PolyMat K data :=
  fun r => Mat.msum (r + 1) (fun i => A i.val ⬝ B (r - i.val))

/-- Polynomial matrix of a single instruction (`z^0` for gates, `(I - P) + z P` for waits). -/
def instrPoly : ClockInstr K J data → PolyMat K data
  | .gate G => fun r => if r = 0 then G else Mat.zero
  | .wait _ _ g => fun r =>
    if r = 0 then guardNotProj g else if r = 1 then guardProj g else Mat.zero

/-- Formal transfer polynomial `U_L(z)` of an instruction list `L` (in execution order). -/
def transferPoly : List (ClockInstr K J data) → PolyMat K data
  | [] => fun r => if r = 0 then Mat.id data else Mat.zero
  | instr :: rest => polyMul (transferPoly rest) (instrPoly instr)

theorem polyMul_id_left (A : PolyMat K data) (r : Nat) :
    polyMul (fun k => if k = 0 then Mat.id data else Mat.zero) A r = A r := by
  simp only [polyMul]
  rw [Mat.msum_congr (f := fun i : Fin (r + 1) =>
    (if i.val = 0 then Mat.id data else Mat.zero) ⬝ A (r - i.val))
    (g := fun i : Fin (r + 1) => if i = 0 then A r else Mat.zero)]
  · exact Mat.msum_ite_eq (r + 1) 0 (fun _ => A r)
  · intro i
    by_cases hi : i = 0
    · subst hi; simp
    · have hiv : i.val ≠ 0 := fun e => hi (Fin.ext e)
      simp [hi, hiv]

theorem polyMul_assoc (C B A : PolyMat K data) (r : Nat) :
    polyMul (polyMul C B) A r = polyMul C (polyMul B A) r := by
  ext y x
  simp only [polyMul, Mat.msum_apply]
  have hf : ∀ (r : Nat) (f : Nat → Nat → Nat → K),
      fsum (r + 1) (fun m =>
        fsum (m.val + 1) (fun i => f i.val (m.val - i.val) (r - m.val))) =
      fsum (r + 1) (fun i =>
        fsum (r - i.val + 1) (fun j => f i.val j.val (r - i.val - j.val))) := by
    intro r f
    induction r generalizing f with
    | zero => simp [fsum_succ']
    | succ r ih =>
      rw [fsum_succ']
      have lhs1 :
          fsum (r + 1) (fun m =>
            fsum (m.castSucc.val + 1)
              (fun i => f i.val (m.castSucc.val - i.val) (r + 1 - m.castSucc.val))) =
          fsum (r + 1) (fun i =>
            fsum (r - i.val + 1) (fun j => f i.val j.val (r - i.val - j.val + 1))) := by
        have hcongr :
            fsum (r + 1) (fun m =>
              fsum (m.castSucc.val + 1)
                (fun i => f i.val (m.castSucc.val - i.val) (r + 1 - m.castSucc.val))) =
            fsum (r + 1) (fun m =>
              fsum (m.val + 1) (fun i => f i.val (m.val - i.val) (r - m.val + 1))) := by
          refine fsum_congr fun m => fsum_congr (n := m.val + 1) fun i => ?_
          have hm : m.val ≤ r := Nat.le_of_lt_succ m.isLt
          have h1 : m.castSucc.val = m.val := rfl
          have h2 : r + 1 - m.castSucc.val = r - m.val + 1 := by rw [h1]; omega
          exact congrArg (fun a => f i.val (m.val - i.val) a) h2
        rw [hcongr]
        exact ih (fun i j l => f i j (l + 1))
      have lhs2 :
          fsum ((Fin.last (r + 1)).val + 1)
            (fun i => f i.val ((Fin.last (r + 1)).val - i.val) (r + 1 - (Fin.last (r + 1)).val)) =
          fsum (r + 1) (fun i => f i.val (r - i.val + 1) 0) + f (r + 1) 0 0 := by
        have hlast : (Fin.last (r + 1)).val = r + 1 := Fin.val_last _
        rw [hlast, Nat.sub_self, fsum_succ']
        congr 1
        · refine fsum_congr (n := r + 1) fun i => ?_
          have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
          have h1 : (i.castSucc).val = i.val := rfl
          have h2 : r + 1 - i.val = r - i.val + 1 := by omega
          rw [h1, h2]
        · simp [Fin.val_last]
      rw [lhs1, lhs2]
      have rhs_split :
          fsum (r + 2) (fun i =>
            fsum (r + 1 - i.val + 1) (fun j => f i.val j.val (r + 1 - i.val - j.val))) =
          fsum (r + 1) (fun i =>
            fsum (r + 1 - i.val + 1) (fun j => f i.val j.val (r + 1 - i.val - j.val))) +
          f (r + 1) 0 0 := by
        rw [fsum_succ']
        congr 1
        have hlast : (Fin.last (r + 1)).val = r + 1 := Fin.val_last _
        rw [hlast, Nat.sub_self, fsum_succ', fsum_zero_dim, K_zero_add]
        rfl
      rw [rhs_split]
      have step_left :
          fsum (r + 1) (fun i =>
            fsum (r - i.val + 1) (fun j => f i.val j.val (r - i.val - j.val + 1))) +
          fsum (r + 1) (fun i => f i.val (r - i.val + 1) 0) =
          fsum (r + 1) (fun i =>
            fsum (r + 1 - i.val + 1) (fun j => f i.val j.val (r + 1 - i.val - j.val))) := by
        unfold fsum
        rw [← lsum_add]
        refine lsum_congr fun i _ => ?_
        have hi : i.val ≤ r := Nat.le_of_lt_succ i.isLt
        have hstep : r + 1 - i.val = r - i.val + 1 := by omega
        change fsum (r - i.val + 1) (fun j => f i.val j.val (r - i.val - j.val + 1)) +
          f i.val (r - i.val + 1) 0 =
          fsum (r + 1 - i.val + 1) (fun j => f i.val j.val (r + 1 - i.val - j.val))
        conv => rhs; rw [hstep, fsum_succ']
        congr 1
        · refine fsum_congr (n := r - i.val + 1) fun j => ?_
          have hj : j.val ≤ r - i.val := Nat.le_of_lt_succ j.isLt
          have h1 : (j.castSucc).val = j.val := rfl
          have h2 : r - i.val + 1 - j.val = r - i.val - j.val + 1 := by omega
          rw [h1, h2]
        · simp [Fin.val_last]
      rw [← step_left]
      grind
  have hgoal :
      fsum (r + 1) (fun m => (polyMul C B m.val ⬝ A (r - m.val)) y x) =
      fsum (r + 1) (fun i => (C i.val ⬝ polyMul B A (r - i.val)) y x) := by
    have lhs_expand :
        fsum (r + 1) (fun m => (polyMul C B m.val ⬝ A (r - m.val)) y x) =
        fsum (r + 1) (fun m =>
          fsum (m.val + 1) (fun i => ((C i.val ⬝ B (m.val - i.val)) ⬝ A (r - m.val)) y x)) := by
      refine fsum_congr fun m => ?_
      simp only [polyMul, Mat.msum_mul, Mat.msum_apply]
    have rhs_expand :
        fsum (r + 1) (fun i => (C i.val ⬝ polyMul B A (r - i.val)) y x) =
        fsum (r + 1) (fun i =>
          fsum (r - i.val + 1) (fun j => (C i.val ⬝ (B j.val ⬝ A (r - i.val - j.val))) y x)) := by
      refine fsum_congr fun i => ?_
      simp only [polyMul, Mat.mul_msum, Mat.msum_apply]
    rw [lhs_expand, rhs_expand, hf r (fun i j l => (C i ⬝ B j ⬝ A l) y x)]
    refine fsum_congr fun i => fsum_congr fun j => ?_
    rw [Mat.mul_assoc]
  simpa only [polyMul, Mat.msum_apply] using hgoal

private theorem msum_zero_fn' (n : Nat) :
    Mat.msum n (fun _ => (Mat.zero : Mat K xs ys)) = Mat.zero := by
  ext y x; simp [Mat.msum_apply]

private theorem msum_zero_dim' (f : Fin 0 → Mat K xs ys) : Mat.msum 0 f = Mat.zero := by
  ext y x; simp [Mat.msum_apply]

private theorem msum_succ_left (n : Nat) (f : Fin (n + 1) → Mat K xs ys) :
    Mat.msum (n + 1) f = f 0 + Mat.msum n (fun i => f i.succ) := by
  ext y x; simp [Mat.msum_apply, fsum_succ]

private theorem msum_succ_right (n : Nat) (f : Fin (n + 1) → Mat K xs ys) :
    Mat.msum (n + 1) f = Mat.msum n (fun i => f i.castSucc) + f (Fin.last n) := by
  ext y x; simp [Mat.msum_apply, fsum_succ']

theorem polyMul_id_right (A : PolyMat K data) (r : Nat) :
    polyMul A (fun k => if k = 0 then Mat.id data else Mat.zero) r = A r := by
  simp only [polyMul]
  rw [Mat.msum_congr (f := fun i : Fin (r + 1) =>
    A i.val ⬝ (if r - i.val = 0 then Mat.id data else Mat.zero))
    (g := fun i : Fin (r + 1) => if i = Fin.last r then A r else Mat.zero)]
  · exact Mat.msum_ite_eq (r + 1) (Fin.last r) (fun _ => A r)
  · intro i
    by_cases hi : i = Fin.last r
    · subst hi; simp
    · have hiv : i.val < r := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
        (fun e => hi (Fin.ext e))
      have hsub : r - i.val ≠ 0 := by omega
      simp [hi, hsub]

theorem transferPoly_append (p₁ p₂ : List (ClockInstr K J data)) (r : Nat) :
    transferPoly (p₁ ++ p₂) r = polyMul (transferPoly p₂) (transferPoly p₁) r := by
  induction p₁ generalizing r with
  | nil =>
    rw [List.nil_append, transferPoly]
    exact (polyMul_id_right (transferPoly p₂) r).symm
  | cons x p₁ ih =>
    rw [List.cons_append, transferPoly, transferPoly]
    have hcongr : polyMul (transferPoly (p₁ ++ p₂)) (instrPoly x) r =
        polyMul (polyMul (transferPoly p₂) (transferPoly p₁)) (instrPoly x) r := by
      simp only [polyMul]
      refine Mat.msum_congr fun i => ?_
      change transferPoly (p₁ ++ p₂) i.val ⬝ instrPoly x (r - i.val) =
        polyMul (transferPoly p₂) (transferPoly p₁) i.val ⬝ instrPoly x (r - i.val)
      rw [ih i.val]
    rw [hcongr, polyMul_assoc]

theorem polyMul_gate_right (P : PolyMat K data) (G : Mat K data data) (r : Nat) :
    polyMul (instrPoly (.gate G : ClockInstr K J data)) P r = G ⬝ P r := by
  simp only [polyMul]
  rw [msum_succ_left]
  simp only [Fin.val_zero, instrPoly, ite_true, Nat.sub_zero]
  have rest : Mat.msum r (fun i =>
      (if i.succ.val = 0 then G else Mat.zero) ⬝ P (r - i.succ.val)) = Mat.zero := by
    have : (fun i : Fin r => (if i.succ.val = 0 then G else Mat.zero) ⬝ P (r - i.succ.val)) =
        fun _ => Mat.zero := by
      funext i; simp
    rw [this, msum_zero_fn']
  rw [rest, Mat.add_zero]

theorem polyMul_wait_right (P : PolyMat K data) (j : Fin (J + 1)) (hj : j ≠ 0)
    (g : Basis data → Bool) :
    (polyMul (instrPoly (.wait j hj g : ClockInstr K J data)) P 0 =
      guardNotProj g ⬝ P 0) ∧
    (∀ r : Nat, polyMul (instrPoly (.wait j hj g : ClockInstr K J data)) P (r + 1) =
      guardNotProj g ⬝ P (r + 1) + guardProj g ⬝ P r) := by
  constructor
  · simp only [polyMul, msum_succ_right, msum_zero_dim', Mat.zero_add]
    simp [instrPoly]
  · intro r
    simp only [polyMul]
    rw [msum_succ_left]
    simp only [Fin.val_zero, instrPoly, ite_true, Nat.sub_zero]
    rw [msum_succ_left]
    simp only [Fin.val_succ, Fin.val_zero, Nat.zero_add]
    have h10 : (1 : Nat) ≠ 0 := by decide
    simp only [h10, ite_false, ite_true, Nat.add_sub_add_right]
    have rest : Mat.msum r (fun i =>
        (if i.val + 1 + 1 = 0 then guardNotProj g
         else if i.val + 1 + 1 = 1 then guardProj g else Mat.zero) ⬝
          P (r - (i.val + 1))) = Mat.zero := by
      have : (fun i : Fin r =>
          (if i.val + 1 + 1 = 0 then guardNotProj g
           else if i.val + 1 + 1 = 1 then guardProj g else Mat.zero) ⬝
            P (r - (i.val + 1))) = fun _ => Mat.zero := by
        funext i
        have h2 : i.val + 1 + 1 ≠ 0 := by omega
        have h3 : i.val + 1 + 1 ≠ 1 := by omega
        simp only [h2, h3, ite_false, Mat.zero_mul]
      rw [this, msum_zero_fn']
    rw [rest, Mat.add_zero, Nat.add_sub_cancel]

private theorem list_snoc_rec {α : Type _} {motive : List α → Prop}
    (nil : motive []) (snoc : ∀ xs x, motive xs → motive (xs ++ [x])) :
    ∀ l, motive l := by
  intro l
  suffices h : ∀ (n : Nat) (l : List α), l.length = n → motive l from h l.length l rfl
  intro n
  induction n with
  | zero =>
    intro l hl
    cases l
    · exact nil
    · simp at hl
  | succ n ih =>
    intro l hl
    match hrev : l.reverse with
    | [] =>
      have : l = [] := List.reverse_eq_nil_iff.mp hrev
      subst this; simp at hl
    | x :: rx =>
      have hl' : l = rx.reverse ++ [x] := by
        have := congrArg List.reverse hrev
        simpa using this
      have hlen : rx.reverse.length = n := by
        have := congrArg List.length hl'
        simp only [List.length_append, List.length_singleton] at this
        omega
      rw [hl']
      exact snoc rx.reverse x (ih rx.reverse hlen)

/-- **Transfer Polynomial Identity (`docs/operational-semantics.tex` §5.2)**:
for any prefix `p₁` of `L` with `DistinctSites L`,
`aAfter L p₁ v₀ r = (transferPoly p₁ r) ⬝ v₀`. -/
theorem aAfter_eq_transferPoly (L p₁ p₂ : List (ClockInstr K J data))
    (hL : L = p₁ ++ p₂) (hNodup : DistinctSites L) (v₀ : Vec K data) (r : Nat) :
    aAfter L p₁ v₀ r = transferPoly p₁ r ⬝ v₀ := by
  induction p₁ using list_snoc_rec generalizing p₂ r with
  | nil =>
    cases r with
    | zero =>
      simp only [aAfter, stateAfter, applyList, roundEntrance, sector_initRun_zero,
        transferPoly, ite_true, Mat.id_mul]
    | succ r =>
      simp only [aAfter, stateAfter, applyList, roundEntrance, sector_projPending_zero,
        transferPoly, Nat.add_one_ne_zero, ite_false, Mat.zero_mul]
  | snoc p₁ x ih =>
    have hL' : L = p₁ ++ (x :: p₂) := by simpa [List.append_assoc] using hL
    have ih' : ∀ r', aAfter L p₁ v₀ r' = transferPoly p₁ r' ⬝ v₀ :=
      fun r' => ih (x :: p₂) hL' r'
    rw [transferPoly_append]
    cases x with
    | gate G =>
      rw [aAfter_gate, ih' r]
      have hsingle : ∀ k, transferPoly ([ClockInstr.gate G] : List (ClockInstr K J data)) k =
          instrPoly (ClockInstr.gate G : ClockInstr K J data) k :=
        fun k => polyMul_id_left _ k
      have hp : polyMul (transferPoly ([ClockInstr.gate G] : List (ClockInstr K J data)))
            (transferPoly p₁) r =
          polyMul (instrPoly (.gate G : ClockInstr K J data)) (transferPoly p₁) r := by
        simp only [polyMul]
        exact Mat.msum_congr fun i => by rw [hsingle i.val]
      rw [hp, polyMul_gate_right, Mat.mul_assoc]
    | wait j hj g =>
      have hL'' : L = p₁ ++ [.wait j hj g] ++ p₂ := by simpa [List.append_assoc] using hL
      have hrec := swapClock_recurrence L p₁ p₂ j hj g hL'' hNodup v₀ r
      have hsingle : ∀ k,
          transferPoly ([ClockInstr.wait j hj g] : List (ClockInstr K J data)) k =
          instrPoly (.wait j hj g : ClockInstr K J data) k :=
        fun k => polyMul_id_left _ k
      have hp : ∀ k,
          polyMul (transferPoly ([ClockInstr.wait j hj g] : List (ClockInstr K J data)))
            (transferPoly p₁) k =
          polyMul (instrPoly (.wait j hj g : ClockInstr K J data)) (transferPoly p₁) k := by
        intro k
        simp only [polyMul]
        exact Mat.msum_congr fun i => by rw [hsingle i.val]
      have hpw := polyMul_wait_right (transferPoly p₁) j hj g
      cases r with
      | zero =>
        rw [hrec.2.2.1 rfl, ih' 0, hp 0, hpw.1, Mat.mul_assoc]
      | succ r' =>
        rw [hrec.2.2.2 r' rfl, ih' (r' + 1), ih' r', hp (r' + 1), hpw.2 r',
          Mat.add_mul, Mat.mul_assoc, Mat.mul_assoc]

/-- Returned amplitude at round `r` equals the `r`-th coefficient of `U_L(z)` applied to `v₀`:
`roundReturned L v₀ r = (transferPoly L r) ⬝ v₀`. -/
theorem roundReturned_eq_transferPoly (L : List (ClockInstr K J data))
    (hNodup : DistinctSites L) (v₀ : Vec K data) (r : Nat) :
    roundReturned L v₀ r = transferPoly L r ⬝ v₀ :=
  aAfter_eq_transferPoly L L [] (List.append_nil L).symm hNodup v₀ r

end ClockInstr
end Recurrence

end While
end Qif
