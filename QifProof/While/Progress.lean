import QifProof.While.Unfold
import QifProof.While.GradedLoop

/-!
# Operational Machine, Two-Outcome Measurement, and Progress (`docs/operational-semantics.tex` §5)

Formalizes the small-step quantum-classical transition system for `while`:
1. **Two-outcome projective `p₀` measurement (`MeasureP0`)**:
   - Orthogonal projectors `runningMat` (`p₀ = 1`) and `pendingMat` (`p₀ = 0`).
   - Completeness: `(runningMat)† ⬝ runningMat + (pendingMat)† ⬝ pendingMat = I`.
   - Subnormalized instrument outputs: `haltState ρ` / `haltReturn ρ` (tracing out `pos` and
     local `env`) and `contState ρ` (retaining waiting modes intact without uncomputation).
   - Unconditional trace conservation: `Tr(haltReturn ρ) + Tr(contState ρ) = Tr(ρ)`.
2. **One-hot invariant on density operators (`InOneHotMat`)** and preservation under
   forward gates (`ctrlGate`), wait SWAPs (`waitGate`), instruction lists, `contState`,
   and layer expansion (`embedMat ΔJ e₀`).
3. **Small-step operational machine (`MachineConfig`, `ForwardStep`, `MeasureStep`, `ExtendStep`)**:
   - Deterministic forward scan `(round, tree, scan pc ρ) ⟶_fwd ... ⟶_fwd measureP0 ρ'`.
   - Within-round termination in exact `pc.length` forward steps.
   - **Full Operational Progress (`while_operational_progress`)**: every reachable non-halted
     configuration either makes a unique deterministic forward/extend transition or is at
     `measureP0` with a complete two-outcome instrument whose `p₀ = 0` branch reaches a valid
     `round + 1` scan configuration (unconditionally, even when `Tr(haltReturn ρ) = 0`).
-/

namespace Qif
namespace While

open scoped Mat

/-! ## Helper trace & outer-product identities -/

section Helpers
variable {K : Type} [Scalar K] {xs ys : Ports}

theorem trace_add {A B : Mat K xs xs} :
    Mat.trace (A + B) = Mat.trace A + Mat.trace B := by
  simp only [Mat.trace, Mat.add_apply]
  exact bsum_add xs _ _

theorem trace_ptraceL (A : Mat K (xs ++ ys) (xs ++ ys)) :
    Mat.trace (Mat.ptraceL xs ys A) = Mat.trace A := by
  simp only [Mat.trace, Mat.ptraceL]
  rw [bsum_append, bsum_comm]

theorem trace_diag_mul_comm (D₁ D₂ : Mat K xs xs) (ρ : Mat K xs xs) :
    Mat.trace (D₁ ⬝ ρ ⬝ D₂) = Mat.trace ((D₂ ⬝ D₁) ⬝ ρ) := by
  rw [Mat.trace_mul_comm]
  rw [← Mat.mul_assoc]

@[simp] theorem diag_adj (φ : Basis xs → K) :
    (Mat.diag φ : Mat K xs xs)† = Mat.diag (fun x => star (φ x)) := by
  ext y x
  simp only [Mat.adj_apply, Mat.diag_apply]
  by_cases h : x = y
  · subst h; simp
  · have h' : y ≠ x := fun e => h e.symm
    simp [h, h', star_zero]

theorem diag_adj_real (φ : Basis xs → K) (hφ : ∀ x, star (φ x) = φ x) :
    (Mat.diag φ : Mat K xs xs)† = Mat.diag φ := by
  rw [diag_adj]
  exact Mat.diag_congr hφ

end Helpers

/-! ## Two-outcome `p₀` measurement & completeness (`docs/operational-semantics.tex` §5.2) -/

section MeasureP0
variable {K : Type} [Scalar K] {J : Nat} {data env : Ports}

/-- Orthogonal projector onto the active running sector `p₀ = 1`. -/
def runningMat (J : Nat) (data : Ports) :
    Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  Mat.diag (fun pd => if getBit (Basis.split pd).1 0 = 1 then 1 else 0)

private theorem fin2_eq_zero_or_one (x : Fin 2) : x = 0 ∨ x = 1 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr rfl

theorem runningMat_adj :
    (runningMat (K := K) J data)† = runningMat J data := by
  refine diag_adj_real _ fun pd => ?_
  split <;> simp

theorem pendingMat_adj :
    (pendingMat (K := K) (J := J) (data := data))† = pendingMat := by
  refine diag_adj_real _ fun pd => ?_
  split <;> simp

theorem runningMat_idem :
    (runningMat (K := K) J data) ⬝ runningMat J data = runningMat J data := by
  unfold runningMat
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun pd => ?_
  split <;> simp

theorem pendingMat_idem :
    (pendingMat (K := K) (J := J) (data := data)) ⬝ pendingMat = pendingMat := by
  unfold pendingMat
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun pd => ?_
  split <;> simp

theorem runningMat_mul_pendingMat :
    (runningMat (K := K) J data) ⬝ pendingMat = Mat.zero := by
  unfold runningMat pendingMat
  rw [Mat.diag_mul_diag, ← Mat.diag_zero]
  refine Mat.diag_congr fun pd => ?_
  rcases fin2_eq_zero_or_one (getBit (Basis.split pd).1 0) with h | h <;> simp [h]

theorem runningMat_add_pendingMat :
    (runningMat (K := K) J data) + pendingMat = Mat.id (posPorts J ++ data) := by
  unfold runningMat pendingMat
  rw [Mat.diag_add, ← Mat.diag_one]
  refine Mat.diag_congr fun pd => ?_
  rcases fin2_eq_zero_or_one (getBit (Basis.split pd).1 0) with h | h <;> simp [h]

/-- **Measurement completeness** for the end-of-sweep binary projection on `p₀`:
`P_halt† P_halt + P_cont† P_cont = I`. -/
theorem measurement_completeness :
    (runningMat (K := K) J data)† ⬝ runningMat J data +
      (pendingMat (K := K) (J := J) (data := data))† ⬝ pendingMat =
      Mat.id (posPorts J ++ data) := by
  rw [runningMat_adj, pendingMat_adj, runningMat_idem, pendingMat_idem, runningMat_add_pendingMat]

/-- Subnormalized active branch (`p₀ = 1`) before tracing out `pos` and `env`. -/
def haltState (ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env)) :=
  runningMat J (data ++ env) ⬝ ρ ⬝ (runningMat J (data ++ env))†

/-- Subnormalized pending branch (`p₀ = 0`) kept intact for the next sweep. -/
def contState (ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env)) :=
  pendingMat ⬝ ρ ⬝ (pendingMat (J := J) (data := data ++ env))†

/-- Returned data density matrix (`p₀ = 1` branch with position register and `env` traced out). -/
def haltReturn (ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    Mat K data data :=
  Mat.ptraceR data env (Mat.ptraceL (posPorts J) (data ++ env) (haltState ρ))

theorem trace_haltState_add_contState
    (ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    Mat.trace (haltState ρ) + Mat.trace (contState ρ) = Mat.trace ρ := by
  unfold haltState contState
  have h1 : Mat.trace (runningMat J (data ++ env) ⬝ ρ ⬝ (runningMat J (data ++ env))†) =
      Mat.trace (((runningMat J (data ++ env))† ⬝ runningMat J (data ++ env)) ⬝ ρ) := by
    rw [Mat.trace_mul_comm, ← Mat.mul_assoc]
  have h2 : Mat.trace (pendingMat ⬝ ρ ⬝ (pendingMat (J := J) (data := data ++ env))†) =
      Mat.trace (((pendingMat (J := J) (data := data ++ env))† ⬝ pendingMat) ⬝ ρ) := by
    rw [Mat.trace_mul_comm, ← Mat.mul_assoc]
  rw [h1, h2, ← trace_add, ← Mat.add_mul, measurement_completeness, Mat.id_mul]

/-- **Probability / trace conservation of the `p₀` measurement**:
`Tr(haltReturn ρ) + Tr(contState ρ) = Tr(ρ)`, unconditionally (even when `Tr(haltReturn ρ) = 0`). -/
theorem trace_haltReturn_add_contState
    (ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))) :
    Mat.trace (haltReturn ρ) + Mat.trace (contState ρ) = Mat.trace ρ := by
  unfold haltReturn
  rw [Mat.trace_ptraceR, trace_ptraceL]
  exact trace_haltState_add_contState ρ

/-- On a pure state `v ⬝ v†`, `contState` matches `projPending v ⬝ (projPending v)†`. -/
theorem contState_outer (v : Vec K (posPorts J ++ (data ++ env))) :
    contState (v ⬝ v†) = projPending v ⬝ (projPending v)† := by
  simp only [contState, projPending]
  rw [Mat.adj_mul]
  simp only [Mat.mul_assoc]

end MeasureP0

/-! ## One-hot density-matrix subspace invariant and state embedding -/

section OneHotMat
variable {K : Type} [Scalar K] {J : Nat} {data : Ports}

/-- A density matrix on `posPorts J ++ data` lies in the one-hot subspace iff any entry
whose row or column position is non-one-hot vanishes. -/
def InOneHotMat (ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)) : Prop :=
  ∀ p' d' p d, (¬ IsOneHotB p' ∨ ¬ IsOneHotB p) →
    ρ (Basis.append p' d') (Basis.append p d) = 0

theorem inOneHotMat_outer {v : Vec K (posPorts J ++ data)} (hv : InOneHot v) :
    InOneHotMat (v ⬝ v†) := by
  intro p' d' p d hp
  simp only [Mat.mul_apply, Mat.adj_apply]
  have hf : ∀ u : Unit, v (Basis.append p' d') u * star (v (Basis.append p d) u) = 0 := by
    intro u
    cases u
    rcases hp with hp' | hp
    · rw [hv p' d' hp', K_zero_mul]
    · rw [hv p d hp, star_zero, K_mul_zero]
  rw [bsum_congr hf, bsum_zero]

/-- Density-matrix action of a unitary/linear operator `U`: `ρ ↦ U ⬝ ρ ⬝ U†`. -/
def adjoinMat {xs ys : Ports} (U : Mat K xs ys) (ρ : Mat K xs xs) : Mat K ys ys :=
  U ⬝ ρ ⬝ U†

theorem trace_adjoinMat_of_unitary {xs : Ports} {U : Mat K xs xs} (hU : U.Unitary)
    (ρ : Mat K xs xs) : Mat.trace (adjoinMat U ρ) = Mat.trace ρ := by
  unfold adjoinMat
  rw [Mat.trace_mul_comm, ← Mat.mul_assoc, hU.1, Mat.id_mul]

/-- Apply a list of `ClockInstr`s sequentially (left to right) to a density matrix. -/
def applyListMat : List (ClockInstr K J data) →
    Mat K (posPorts J ++ data) (posPorts J ++ data) →
    Mat K (posPorts J ++ data) (posPorts J ++ data)
  | [], ρ => ρ
  | instr :: rest, ρ => applyListMat rest (adjoinMat instr.mat ρ)

theorem applyListMat_outer (L : List (ClockInstr K J data)) (v : Vec K (posPorts J ++ data)) :
    applyListMat L (v ⬝ v†) = ClockInstr.applyList L v ⬝ (ClockInstr.applyList L v)† := by
  induction L generalizing v with
  | nil => rfl
  | cons instr rest ih =>
    simp only [applyListMat, ClockInstr.applyList, adjoinMat]
    have h1 : instr.mat ⬝ (v ⬝ v†) ⬝ instr.mat† =
        (instr.mat ⬝ v) ⬝ (instr.mat ⬝ v)† := by
      rw [Mat.adj_mul]
      simp only [Mat.mul_assoc]
    rw [h1, ih]

/-- Auxiliary: if `U` maps every `InOneHot` vector to `InOneHot` and `U†` maps non-one-hot
positions to non-one-hot vectors? Equivalently, `InOneHotMat` is preserved by `U ⬝ ρ ⬝ U†`
whenever `U (append p' d') (append q c) = 0` whenever `¬ IsOneHotB p'` and `IsOneHotB q`. -/
theorem inOneHotMat_adjoin_of_block (U : Mat K (posPorts J ++ data) (posPorts J ++ data))
    (hRow : ∀ p' d' q c, ¬ IsOneHotB p' → IsOneHotB q →
      U (Basis.append p' d') (Basis.append q c) = 0)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (adjoinMat U ρ) := by
  intro p' d' p d hp
  unfold adjoinMat
  simp only [Mat.mul_apply, Mat.adj_apply]
  rcases hp with hp' | hp
  · have hleft : ∀ x : Basis (posPorts J ++ data),
        (bsum (posPorts J ++ data) fun b =>
          U (Basis.append p' d') b * ρ b x) * star (U (Basis.append p d) x) = 0 := by
      intro x
      have hsum : (bsum (posPorts J ++ data) fun b => U (Basis.append p' d') b * ρ b x) = 0 := by
        rw [bsum_append]
        have h1 : ∀ q : Basis (posPorts J),
            (bsum data fun c => U (Basis.append p' d') (Basis.append q c) *
              ρ (Basis.append q c) x) = 0 := by
          intro q
          have h2 : ∀ c : Basis data,
              U (Basis.append p' d') (Basis.append q c) * ρ (Basis.append q c) x = 0 := by
            intro c
            by_cases hq : IsOneHotB q
            · rw [hRow p' d' q c hp' hq, K_zero_mul]
            · rw [← Basis.append_split x]
              rw [hρ q c (Basis.split x).1 (Basis.split x).2 (Or.inl hq), K_mul_zero]
          rw [bsum_congr h2, bsum_zero]
        rw [bsum_congr h1, bsum_zero]
      rw [hsum, K_zero_mul]
    rw [bsum_congr hleft, bsum_zero]
  · have hright : ∀ x : Basis (posPorts J ++ data),
        (bsum (posPorts J ++ data) fun b =>
          U (Basis.append p' d') b * ρ b x) * star (U (Basis.append p d) x) = 0 := by
      intro x
      rw [← Basis.append_split x]
      let q := (Basis.split x).1
      let c := (Basis.split x).2
      change (bsum (posPorts J ++ data) fun b =>
          U (Basis.append p' d') b * ρ b (Basis.append q c)) *
        star (U (Basis.append p d) (Basis.append q c)) = 0
      by_cases hq : IsOneHotB q
      · rw [hRow p d q c hp hq, star_zero, K_mul_zero]
      · have hsum : (bsum (posPorts J ++ data) fun b =>
            U (Basis.append p' d') b * ρ b (Basis.append q c)) = 0 := by
          rw [bsum_append]
          have h1 : ∀ q' : Basis (posPorts J),
              (bsum data fun c' => U (Basis.append p' d') (Basis.append q' c') *
                ρ (Basis.append q' c') (Basis.append q c)) = 0 := by
            intro q'
            have h2 : ∀ c' : Basis data,
                U (Basis.append p' d') (Basis.append q' c') *
                  ρ (Basis.append q' c') (Basis.append q c) = 0 := by
              intro c'
              rw [hρ q' c' q c (Or.inr hq), K_mul_zero]
            rw [bsum_congr h2, bsum_zero]
          rw [bsum_congr h1, bsum_zero]
        rw [hsum, K_zero_mul]
    rw [bsum_congr hright, bsum_zero]

theorem ctrlRun_inOneHotMat (G : Mat K data data)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (adjoinMat (ctrlRun G) ρ) := by
  refine inOneHotMat_adjoin_of_block (ctrlRun G) (fun p' d' q c hp' hq => ?_) hρ
  rw [ctrlRun_apply]
  have hne : p' ≠ q := fun e => hp' (e ▸ hq)
  by_cases hbit : getBit p' 0 = 1 <;> simp [hne]

theorem ctrlGate_inOneHotMat (G : Mat K data data) (g : Basis data → Bool)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (adjoinMat (ctrlGate G g) ρ) :=
  ctrlRun_inOneHotMat (guardGate G g) hρ

theorem waitGate_inOneHotMat (j : Fin (J + 1)) (g : Basis data → Bool)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (adjoinMat (waitGate j g) ρ) := by
  refine inOneHotMat_adjoin_of_block (waitGate j g) (fun p' d' q c hp' hq => ?_) hρ
  simp only [waitGate, Mat.ofFun_apply, Basis.split_append, waitPerm]
  split
  · have hcd : Basis.append (swapBit0 j q) c ≠ Basis.append p' d' := by
      intro e
      apply hp'
      rw [← (Basis.append_inj.mp e).1, isOneHotB_swapBit0_iff]
      exact hq
    simp [hcd]
  · have hne : q ≠ p' := fun e => hp' (e ▸ hq)
    simp [Basis.append_inj, hne]

theorem instr_inOneHotMat (instr : ClockInstr K J data)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (adjoinMat instr.mat ρ) := by
  cases instr with
  | gate G => exact ctrlRun_inOneHotMat G hρ
  | wait j hj g => exact waitGate_inOneHotMat j g hρ

theorem applyListMat_preserves_oneHotMat (L : List (ClockInstr K J data))
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (applyListMat L ρ) := by
  induction L generalizing ρ with
  | nil => exact hρ
  | cons instr rest ih => exact ih (instr_inOneHotMat instr hρ)

theorem contState_inOneHotMat {env : Ports}
    {ρ : Mat K (posPorts J ++ (data ++ env)) (posPorts J ++ (data ++ env))}
    (hρ : InOneHotMat ρ) : InOneHotMat (contState ρ) := by
  refine inOneHotMat_adjoin_of_block (pendingMat (J := J) (data := data ++ env)) ?_ hρ
  intro p' d' q c hp' hq
  simp only [pendingMat, Mat.diag_apply]
  have hne : Basis.append q c ≠ Basis.append p' d' := fun e =>
    hp' ((Basis.append_inj.mp e.symm).1 ▸ hq)
  simp [hne]

/-- Initialize a density matrix on `data` in the running sector `|0⟩⟨0|`. -/
def initMat (ρ₀ : Mat K data data) : Mat K (posPorts J ++ data) (posPorts J ++ data) :=
  (Mat.ket (oneHotBasis 0) ⬝ (Mat.ket (oneHotBasis 0))†) ⊗ₖ ρ₀

theorem initMat_inOneHotMat (ρ₀ : Mat K data data) : InOneHotMat (J := J) (initMat ρ₀) := by
  intro p' d' p d hp
  simp only [initMat, Mat.kron_apply_append, Mat.mul_apply, Mat.adj_apply, Mat.ket_apply]
  have hk : ∀ x y : Basis (posPorts J),
      ¬ IsOneHotB x →
      (bsum (xs := []) (fun u => (if x = oneHotBasis 0 then (1 : K) else 0) *
        star (if y = oneHotBasis 0 then (1 : K) else 0))) = 0 := by
    intro x y hx
    have hne : x ≠ oneHotBasis 0 := fun e => hx (e ▸ isOneHotB_oneHotBasis 0)
    simp [hne]
  have hk' : ∀ x y : Basis (posPorts J),
      ¬ IsOneHotB y →
      (bsum (xs := []) (fun u => (if x = oneHotBasis 0 then (1 : K) else 0) *
        star (if y = oneHotBasis 0 then (1 : K) else 0))) = 0 := by
    intro x y hy
    have hne : y ≠ oneHotBasis 0 := fun e => hy (e ▸ isOneHotB_oneHotBasis 0)
    simp [hne, star_zero]
  rcases hp with hp' | hp
  · rw [hk p' p hp', K_zero_mul]
  · rw [hk' p' p hp, K_zero_mul]

theorem trace_initMat (ρ₀ : Mat K data data) :
    Mat.trace (initMat (J := J) ρ₀) = Mat.trace ρ₀ := by
  unfold initMat
  rw [Mat.trace_kron]
  have hk : Mat.trace (Mat.ket (oneHotBasis (J := J) (0 : Fin (J + 1))) ⬝
      (Mat.ket (oneHotBasis (J := J) (0 : Fin (J + 1))))† :
      Mat K (posPorts J) (posPorts J)) = 1 := by
    rw [Mat.trace_mul_comm]
    have hiso : (Mat.ket (oneHotBasis (J := J) (0 : Fin (J + 1))) :
        Mat K [] (posPorts J)).Isometry := by
      unfold Mat.Isometry
      funext u v
      cases u; cases v
      simp only [Mat.mul_apply, Mat.adj_apply, Mat.ket_apply, Mat.id_apply, ite_true]
      have hf : ∀ x : Basis (posPorts J),
          star (if x = oneHotBasis (0 : Fin (J + 1)) then (1 : K) else 0) *
            (if x = oneHotBasis (0 : Fin (J + 1)) then (1 : K) else 0) =
          if x = oneHotBasis (0 : Fin (J + 1)) then (1 : K) else 0 := by
        intro x
        by_cases hx : x = oneHotBasis (0 : Fin (J + 1)) <;> simp [hx, star_one', star_zero]
      rw [bsum_congr hf, bsum_ite_eq (posPorts J) (oneHotBasis (0 : Fin (J + 1))) (fun _ => (1 : K))]
    rw [hiso]
    simp [Mat.trace, Mat.id_apply]
  rw [hk, K_one_mul]

/-- Embed a density matrix from `posPorts J ++ data` to `posPorts (J + ΔJ) ++ (data ++ env)`
by zero-padding the `ΔJ` fresh position bits and preparing the new environment wires in `|e₀⟩⟨e₀|`. -/
def embedMat {env : Ports} (ΔJ : Nat) (e₀ : Basis env)
    (ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)) :
    Mat K (posPorts (J + ΔJ) ++ (data ++ env)) (posPorts (J + ΔJ) ++ (data ++ env)) :=
  fun pde' pde =>
    let (p', de') := Basis.split pde'
    let (d', e') := Basis.split de'
    let (p, de) := Basis.split pde
    let (d, e) := Basis.split de
    if isOldPos ΔJ p' = true ∧ e' = e₀ ∧ isOldPos ΔJ p = true ∧ e = e₀ then
      ρ (Basis.append (projOldPos ΔJ p') d') (Basis.append (projOldPos ΔJ p) d)
    else 0

theorem embedMat_apply {env : Ports} (ΔJ : Nat) (e₀ : Basis env)
    (ρ : Mat K (posPorts J ++ data) (posPorts J ++ data))
    (p' : Basis (posPorts (J + ΔJ))) (d' : Basis data) (e' : Basis env)
    (p : Basis (posPorts (J + ΔJ))) (d : Basis data) (e : Basis env) :
    embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e')) (Basis.append p (Basis.append d e)) =
      if isOldPos ΔJ p' = true ∧ e' = e₀ ∧ isOldPos ΔJ p = true ∧ e = e₀ then
        ρ (Basis.append (projOldPos ΔJ p') d') (Basis.append (projOldPos ΔJ p) d)
      else 0 := by
  simp [embedMat]

theorem embedMat_outer {env : Ports} (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data)) :
    embedMat ΔJ e₀ (v ⬝ v†) = embedState ΔJ e₀ v ⬝ (embedState ΔJ e₀ v)† := by
  ext pde' pde
  rw [← Basis.append_split pde', ← Basis.append_split (Basis.split pde').2,
      ← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  rw [embedMat_apply]
  simp only [Mat.mul_apply, bsum_nil, Mat.adj_apply, embedState_apply]
  split <;> rename_i h
  · simp [h]
  · by_cases h1 : isOldPos ΔJ (Basis.split pde').1 = true ∧ (Basis.split (Basis.split pde').2).2 = e₀
    · have h2 : ¬(isOldPos ΔJ (Basis.split pde).1 = true ∧ (Basis.split (Basis.split pde).2).2 = e₀) :=
        fun h2 => h ⟨h1.1, h1.2, h2.1, h2.2⟩
      simp [h1, h2, star_zero, K_mul_zero]
    · simp [h1, K_zero_mul]

theorem embedMat_inOneHotMat {env : Ports} (ΔJ : Nat) (e₀ : Basis env)
    {ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)} (hρ : InOneHotMat ρ) :
    InOneHotMat (embedMat ΔJ e₀ ρ) := by
  intro p' de' p de hp
  rw [← Basis.append_split de', ← Basis.append_split de, embedMat_apply]
  split
  · next h =>
    apply hρ
    rcases hp with hp' | hp
    · left
      intro hoh
      apply hp'
      rcases hoh with ⟨k, hk⟩
      have hproj : projOldPos ΔJ p' = oneHotBasis k :=
        basisToPos_injective (hk.trans (basisToPos_posToBasis_eq _).symm)
      have h' := embedPosBasis_projOldPos ΔJ h.1
      rw [hproj, embedPosBasis_oneHot] at h'
      rw [← h']
      exact isOneHotB_oneHotBasis _
    · right
      intro hoh
      apply hp
      rcases hoh with ⟨k, hk⟩
      have hproj : projOldPos ΔJ p = oneHotBasis k :=
        basisToPos_injective (hk.trans (basisToPos_posToBasis_eq _).symm)
      have h' := embedPosBasis_projOldPos ΔJ h.2.2.1
      rw [hproj, embedPosBasis_oneHot] at h'
      rw [← h']
      exact isOneHotB_oneHotBasis _
  · rfl

theorem trace_embedMat {env : Ports} (ΔJ : Nat) (e₀ : Basis env)
    (ρ : Mat K (posPorts J ++ data) (posPorts J ++ data)) :
    Mat.trace (embedMat ΔJ e₀ ρ) = Mat.trace ρ := by
  simp only [Mat.trace]
  rw [bsum_append, bsum_append]
  have hsum_pos : ∀ p' : Basis (posPorts (J + ΔJ)),
      (bsum data fun d' => bsum env fun e' =>
        embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e'))
          (Basis.append p' (Basis.append d' e'))) =
      if isOldPos ΔJ p' = true then
        bsum data fun d' => ρ (Basis.append (projOldPos ΔJ p') d')
          (Basis.append (projOldPos ΔJ p') d')
      else 0 := by
    intro p'
    by_cases hp : isOldPos ΔJ p' = true
    · simp only [hp, ite_true]
      apply bsum_congr; intro d'
      have hf : ∀ e' : Basis env,
          embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e'))
            (Basis.append p' (Basis.append d' e')) =
          if e' = e₀ then
            ρ (Basis.append (projOldPos ΔJ p') d') (Basis.append (projOldPos ΔJ p') d')
          else 0 := by
        intro e'
        rw [embedMat_apply]
        by_cases he : e' = e₀ <;> simp [hp, he]
      rw [bsum_congr hf, bsum_ite_eq]
    · have hzero : ∀ d' : Basis data, ∀ e' : Basis env,
          embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e'))
            (Basis.append p' (Basis.append d' e')) = 0 := by
        intro d' e'; rw [embedMat_apply]; simp [hp]
      have hzero2 : ∀ d' : Basis data,
          (bsum env fun e' => embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e'))
            (Basis.append p' (Basis.append d' e'))) = 0 := by
        intro d'; rw [bsum_congr (hzero d'), bsum_zero]
      simp [hp]
      rw [bsum_congr hzero2, bsum_zero]
  have hinner : (bsum (posPorts (J + ΔJ)) fun p' => bsum (data ++ env) fun de' =>
      embedMat ΔJ e₀ ρ (Basis.append p' de') (Basis.append p' de')) =
      bsum (posPorts (J + ΔJ)) fun p' => bsum data fun d' => bsum env fun e' =>
        embedMat ΔJ e₀ ρ (Basis.append p' (Basis.append d' e'))
          (Basis.append p' (Basis.append d' e')) := by
    apply bsum_congr; intro p'; exact bsum_append data _
  rw [hinner, bsum_congr hsum_pos]
  -- Biject old-position basis `Basis (posPorts J)` via `embedPosBasis ΔJ` and `projOldPos ΔJ`.
  have h1 : (bsum (posPorts (J + ΔJ)) fun p' =>
      if isOldPos ΔJ p' = true then
        bsum data fun d' => ρ (Basis.append (projOldPos ΔJ p') d')
          (Basis.append (projOldPos ΔJ p') d')
      else 0) =
      bsum (posPorts J) fun q =>
        bsum data fun d' => ρ (Basis.append q d') (Basis.append q d') := by
    have hL : (bsum (posPorts (J + ΔJ)) fun p' =>
        if isOldPos ΔJ p' = true then
          bsum data fun d' => ρ (Basis.append (projOldPos ΔJ p') d')
            (Basis.append (projOldPos ΔJ p') d')
        else 0) =
        bsum (posPorts (J + ΔJ)) fun p' =>
          bsum (posPorts J) fun q =>
            if p' = embedPosBasis ΔJ q then
              bsum data fun d' => ρ (Basis.append q d') (Basis.append q d')
            else 0 := by
      apply bsum_congr; intro p'
      by_cases hp : isOldPos ΔJ p' = true
      · simp only [hp, ite_true]
        have huniq : ∀ q : Basis (posPorts J),
            (if p' = embedPosBasis ΔJ q then
              bsum data fun d' => ρ (Basis.append q d') (Basis.append q d')
            else 0) =
            if q = projOldPos ΔJ p' then
              bsum data fun d' => ρ (Basis.append (projOldPos ΔJ p') d')
                (Basis.append (projOldPos ΔJ p') d')
            else 0 := by
          intro q
          by_cases hq : q = projOldPos ΔJ p'
          · subst hq
            have heq : p' = embedPosBasis ΔJ (projOldPos ΔJ p') :=
              (embedPosBasis_projOldPos ΔJ hp).symm
            simp only [ite_true]
            split
            · rfl
            · next hne => exact absurd heq hne
          · have hne : p' ≠ embedPosBasis ΔJ q := by
              intro e
              apply hq
              have := congrArg (projOldPos ΔJ) e
              rw [projOldPos_embedPosBasis] at this
              exact this.symm
            simp only [hne, hq, ite_false]
        rw [bsum_congr huniq, bsum_ite_eq]
      · simp [hp]
        symm
        have hzeroq : ∀ q : Basis (posPorts J),
            (if p' = embedPosBasis ΔJ q then
              bsum data fun d' => ρ (Basis.append q d') (Basis.append q d')
            else 0) = 0 := by
          intro q
          have hne : p' ≠ embedPosBasis ΔJ q := fun e => by
            apply hp; rw [e, isOldPos_embedPosBasis]
          simp [hne]
        rw [bsum_congr hzeroq, bsum_zero]
    rw [hL, bsum_comm]
    apply bsum_congr; intro q
    exact bsum_ite_eq (posPorts (J + ΔJ)) (embedPosBasis ΔJ q) _
  exact h1

end OneHotMat

/-! ## Small-step round operational machine & progress (`docs/operational-semantics.tex` §5.2, §5.4) -/

section OperationalMachine
variable {K : Type} [Scalar K] {data : Ports}

/-- Layer expansion strategy matching `docs/operational-semantics.tex` §5.2:
each round `r` has position count `J r`, cumulative environment ports `env r`,
expanded tree `tree r`, and fresh environment extension `(ΔJ r, envAdd r, initEnv r)`
producing `(J (r + 1), env (r + 1))` by `tree r → tree (r + 1)` via `IsExpansion`. -/
structure RoundStrategy (K : Type) [Scalar K] (data : Ports) where
  J : Nat → Nat
  env : Nat → Ports
  envAdd : Nat → Ports
  ΔJ : Nat → Nat
  initEnv : ∀ r, Basis (envAdd r)
  hJ : ∀ r, J (r + 1) = J r + ΔJ r
  hEnv : ∀ r, env (r + 1) = env r ++ envAdd r
  tree : ∀ r, UnfoldTree K (J r) (data ++ env r)
  hExp : ∀ r,
    IsExpansion (ΔJ r) (tree r)
      ((hJ r).symm ▸ (by rw [hEnv r, List.append_assoc] :
        data ++ env (r + 1) = (data ++ env r) ++ envAdd r) ▸ tree (r + 1))

/-- Phase of a single sweep in the small-step machine (`docs/operational-semantics.tex` §5.2). -/
inductive MachinePhase (K : Type) [Scalar K] (S : RoundStrategy K data) (r : Nat) where
  | scan (pc : List (ClockInstr K (S.J r) (data ++ S.env r)))
      (state : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
                     (posPorts (S.J r) ++ (data ++ S.env r)))
  | measureP0
      (state : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
                     (posPorts (S.J r) ++ (data ++ S.env r)))
  | extend
      (pending : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
                       (posPorts (S.J r) ++ (data ++ S.env r)))

/-- Top-level operational machine configuration: active round configuration or halted `done`. -/
inductive MachineConfig (K : Type) [Scalar K] (S : RoundStrategy K data) where
  | active (r : Nat) (phase : MachinePhase K S r)
  | done (returned : Mat K data data)

/-- Initial machine configuration for round `0` on normalized input `ρ₀`. -/
def initConfig (S : RoundStrategy K data) (ρ₀ : Mat K (data ++ S.env 0) (data ++ S.env 0)) :
    MachineConfig K S :=
  .active 0 (.scan (S.tree 0).flatten (initMat ρ₀))

/-- Transport the embedded pending density matrix into the `(r + 1)`-round layout. -/
def expandState (S : RoundStrategy K data) (r : Nat)
    (pending : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
                     (posPorts (S.J r) ++ (data ++ S.env r))) :
    Mat K (posPorts (S.J (r + 1)) ++ (data ++ S.env (r + 1)))
          (posPorts (S.J (r + 1)) ++ (data ++ S.env (r + 1))) :=
  (S.hJ r).symm ▸ (by rw [S.hEnv r, List.append_assoc] :
    data ++ S.env (r + 1) = (data ++ S.env r) ++ S.envAdd r) ▸
      embedMat (S.ΔJ r) (S.initEnv r) pending

/-- Deterministic forward/extension step (no backward/adjoint execution of the program list). -/
inductive DetStep (S : RoundStrategy K data) :
    MachineConfig K S → MachineConfig K S → Prop where
  | instr {r instr rest ρ} :
      DetStep S (.active r (.scan (instr :: rest) ρ))
                (.active r (.scan rest (adjoinMat instr.mat ρ)))
  | endScan {r ρ} :
      DetStep S (.active r (.scan [] ρ))
                (.active r (.measureP0 ρ))
  | expand {r pending} :
      DetStep S (.active r (.extend pending))
                (.active (r + 1) (.scan (S.tree (r + 1)).flatten (expandState S r pending)))

/-- Reflexive-transitive closure of deterministic steps. -/
inductive DetStar (S : RoundStrategy K data) :
    MachineConfig K S → MachineConfig K S → Prop where
  | refl (c : MachineConfig K S) : DetStar S c c
  | step {c₁ c₂ c₃} : DetStep S c₁ c₂ → DetStar S c₂ c₃ → DetStar S c₁ c₃

/-- Binary projective measurement instrument at `measureP0`:
`true` (`p₀ = 1`) halts and returns `haltReturn ρ`;
`false` (`p₀ = 0`) retains `contState ρ` in `extend` for round `r + 1`. -/
inductive MeasureStep (S : RoundStrategy K data) :
    MachineConfig K S → Bool → MachineConfig K S → Prop where
  | halt {r ρ} :
      MeasureStep S (.active r (.measureP0 ρ)) true (.done (haltReturn ρ))
  | cont {r ρ} :
      MeasureStep S (.active r (.measureP0 ρ)) false (.active r (.extend (contState ρ)))

/-- Well-formedness / one-hot invariant on `MachineConfig`. -/
def ConfigWF (S : RoundStrategy K data) : MachineConfig K S → Prop
  | .active _ (.scan _ ρ) => InOneHotMat ρ
  | .active _ (.measureP0 ρ) => InOneHotMat ρ
  | .active _ (.extend ρ) => InOneHotMat ρ
  | .done _ => True

/-- **Within-round determinism**: every `DetStep` has at most one successor. -/
theorem detStep_deterministic (S : RoundStrategy K data) {c c₁ c₂ : MachineConfig K S}
    (h₁ : DetStep S c c₁) (h₂ : DetStep S c c₂) : c₁ = c₂ := by
  cases h₁ <;> cases h₂ <;> rfl

private theorem inOneHotMat_cast {J₁ J₂ : Nat} {d₁ d₂ : Ports}
    (hJ : J₁ = J₂) (hd : d₁ = d₂)
    {ρ : Mat K (posPorts J₁ ++ d₁) (posPorts J₁ ++ d₁)}
    (hρ : InOneHotMat ρ) :
    InOneHotMat (hJ ▸ hd ▸ ρ) := by
  subst hJ; subst hd; exact hρ

/-- `DetStep` preserves the one-hot density-matrix invariant `ConfigWF`. -/
theorem detStep_preserves_wf (S : RoundStrategy K data) {c₁ c₂ : MachineConfig K S}
    (h₁ : ConfigWF S c₁) (hstep : DetStep S c₁ c₂) : ConfigWF S c₂ := by
  cases hstep with
  | instr => exact instr_inOneHotMat _ h₁
  | endScan => exact h₁
  | @expand r pending =>
    have hEmb : InOneHotMat (embedMat (S.ΔJ r) (S.initEnv r) pending) :=
      embedMat_inOneHotMat (S.ΔJ r) (S.initEnv r) h₁
    exact inOneHotMat_cast (S.hJ r).symm
      (by rw [S.hEnv r, List.append_assoc]) hEmb

/-- `MeasureStep` preserves `ConfigWF` in both outcomes. -/
theorem measureStep_preserves_wf (S : RoundStrategy K data) {c₁ c₂ : MachineConfig K S} {b : Bool}
    (h₁ : ConfigWF S c₁) (hm : MeasureStep S c₁ b c₂) : ConfigWF S c₂ := by
  cases hm with
  | halt => trivial
  | cont => exact contState_inOneHotMat h₁

/-- **Within-round finite termination to measurement**:
any `scan pc ρ` reaches `measureP0 (applyListMat pc ρ)` deterministically in finitely many steps,
preserving `InOneHotMat` and (when instructions are unitary) total trace. -/
theorem scan_reaches_measureP0 (S : RoundStrategy K data) (r : Nat)
    (pc : List (ClockInstr K (S.J r) (data ++ S.env r)))
    (ρ : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
               (posPorts (S.J r) ++ (data ++ S.env r))) :
    DetStar S (.active r (.scan pc ρ)) (.active r (.measureP0 (applyListMat pc ρ))) := by
  induction pc generalizing ρ with
  | nil =>
    exact DetStar.step .endScan (DetStar.refl _)
  | cons instr rest ih =>
    exact DetStar.step .instr (ih (adjoinMat instr.mat ρ))

/-- **Full Operational Progress (`docs/operational-semantics.tex` §5.4)**:
Every well-formed non-halted machine configuration (`c ≠ done _`) satisfies:
1. If it is in `scan` or `extend`, it takes a unique deterministic step `c ⟶_det c'` preserving `ConfigWF`.
2. If it is in `measureP0 ρ`, BOTH outcomes of the complete two-outcome measurement exist:
   `halt` yields `.done (haltReturn ρ)`, `cont` yields `.active r (.extend (contState ρ))` (which
   immediately advances to round `r + 1`), both preserve `ConfigWF`, and total trace is conserved:
   `Tr(haltReturn ρ) + Tr(contState ρ) = Tr(ρ)`.
In particular, progress holds unconditionally — even when `Tr(haltReturn ρ) = 0`! -/
theorem while_operational_progress (S : RoundStrategy K data) {c : MachineConfig K S}
    (hwf : ConfigWF S c) (hnotDone : ∀ out, c ≠ .done out) :
    (∃ c', DetStep S c c' ∧ ConfigWF S c' ∧ ∀ c'', DetStep S c c'' → c'' = c') ∨
    (∃ r ρ nextCfg,
      c = .active r (.measureP0 ρ) ∧
      MeasureStep S c true (.done (haltReturn ρ)) ∧
      MeasureStep S c false (.active r (.extend (contState ρ))) ∧
      DetStep S (.active r (.extend (contState ρ))) nextCfg ∧
      ConfigWF S nextCfg ∧
      Mat.trace (haltReturn ρ) + Mat.trace (contState ρ) = Mat.trace ρ) := by
  cases c with
  | done out => exact absurd rfl (hnotDone out)
  | active r phase =>
    cases phase with
    | scan pc ρ =>
      cases pc with
      | nil =>
        left
        refine ⟨.active r (.measureP0 ρ), .endScan, hwf, fun c'' hc'' => ?_⟩
        exact detStep_deterministic S hc'' .endScan
      | cons instr rest =>
        left
        refine ⟨.active r (.scan rest (adjoinMat instr.mat ρ)), .instr,
          instr_inOneHotMat instr hwf, fun c'' hc'' => ?_⟩
        exact detStep_deterministic S hc'' .instr
    | extend pending =>
      left
      refine ⟨_, .expand, ?_, fun c'' hc'' => ?_⟩
      · exact detStep_preserves_wf S hwf .expand
      · exact detStep_deterministic S hc'' .expand
    | measureP0 ρ =>
      right
      refine ⟨r, ρ, _, rfl, .halt, .cont, .expand, ?_, trace_haltReturn_add_contState ρ⟩
      exact detStep_preserves_wf S (c₁ := .active r (.extend (contState ρ)))
        (contState_inOneHotMat hwf) .expand

/-- **Progress without finite termination**:
Even when halting probability is zero (`Tr(haltReturn ρ) = 0`), the `p₀ = 0` branch advances
deterministically to round `r + 1` carrying the full trace `Tr(ρ)`. -/
theorem zero_halting_still_progresses (S : RoundStrategy K data) (r : Nat)
    (ρ : Mat K (posPorts (S.J r) ++ (data ++ S.env r))
               (posPorts (S.J r) ++ (data ++ S.env r)))
    (hz : Mat.trace (haltReturn ρ) = 0) :
    ∃ nextCfg,
      MeasureStep S (.active r (.measureP0 ρ)) false (.active r (.extend (contState ρ))) ∧
      DetStep S (.active r (.extend (contState ρ))) nextCfg ∧
      Mat.trace (contState ρ) = Mat.trace ρ := by
  have htr := trace_haltReturn_add_contState ρ
  rw [hz, K_zero_add] at htr
  exact ⟨_, .cont, .expand, htr⟩

end OperationalMachine

end While
end Qif
