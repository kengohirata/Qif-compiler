import QifProof.While.Clock

/-!
# Unfolding Preservation & Earliest Arrival (`docs/operational-semantics.tex` §5.4)

Formalizes the round-by-round instruction list expansion `L_n → L_{n+1}`:
* Embedding `embedState ΔJ e₀` of a state on `(posPorts J ++ data)` into
  `(posPorts (J + ΔJ) ++ (data ++ env))` by padding fresh position bits with `|0⟩` and
  fresh local environment wires with `|e₀⟩` (e.g. `|1⟩^{⊗ e}`).
* Commutation of `embedState` with lifted old gates (`G ⊗ₖ I_env`), lifted old waits,
  `initRun`, and the end-of-round pending projection `projPending`.
* Hierarchical unfolded trees `UnfoldTree`, `WellGuarded`, `MinFrontierDepth`, and `IsExpansion`.
* **Earliest Arrival Lemma** (`earliest_arrival`): a wait site at depth `d` cannot capture
  amplitude before sweep `d - 1` (`r < d - 1 → P_g a_in(r) = 0` and wait slot `= 0`), and
  cannot release amplitude satisfying its guard before sweep `d` (`r < d → P_g a_out(r) = 0`).
* **Unfolding Preservation (Extension Lemma)** (`unfolding_preservation`): if `t₀` has all
  frontiers at depth `≥ n + 1` and `t₁` expands `t₀` by inserting guarded bodies on fresh
  sites and fresh environment wires, then for every sweep `r ≤ n`:
  - `roundEntrance (flatten t₁) (v₀ ⊗ₖ ket e₀) r = embedState ΔJ e₀ (roundEntrance (flatten t₀) v₀ r)`
  - `end-of-sweep live state` in `t₁` equals `embedState ΔJ e₀` of `t₀`'s live state
  - `roundReturned (flatten t₁) (v₀ ⊗ₖ ket e₀) r = roundReturned (flatten t₀) v₀ r ⊗ₖ ket e₀`.
-/

namespace Qif
namespace While

open scoped Mat

/-! ## Position & environment register embedding -/

/-- Cast an old site index `Fin (J + 1)` into `Fin (J + ΔJ + 1)`. -/
def castPos {J : Nat} (ΔJ : Nat) (i : Fin (J + 1)) : Fin (J + ΔJ + 1) :=
  ⟨i.val, by omega⟩

/-- Shift a fresh site offset `Fin ΔJ` into the tail block `Fin (J + ΔJ + 1)`. -/
def natPos (J : Nat) {ΔJ : Nat} (m : Fin ΔJ) : Fin (J + ΔJ + 1) :=
  ⟨J + 1 + m.val, by omega⟩

@[simp] theorem val_castPos {J : Nat} (ΔJ : Nat) (i : Fin (J + 1)) :
    (castPos ΔJ i).val = i.val := rfl

@[simp] theorem val_natPos (J : Nat) {ΔJ : Nat} (m : Fin ΔJ) :
    (natPos J m).val = J + 1 + m.val := rfl

@[simp] theorem castPos_zero {J : Nat} (ΔJ : Nat) :
    castPos ΔJ (0 : Fin (J + 1)) = (0 : Fin (J + ΔJ + 1)) := rfl

@[simp] theorem castPos_inj {J : Nat} (ΔJ : Nat) {i j : Fin (J + 1)} :
    castPos ΔJ i = castPos ΔJ j ↔ i = j := by
  simp [Fin.ext_iff]

@[simp] theorem castPos_eq_zero_iff {J : Nat} (ΔJ : Nat) {i : Fin (J + 1)} :
    castPos ΔJ i = (0 : Fin (J + ΔJ + 1)) ↔ i = 0 := by
  constructor <;> intro h <;> exact Fin.ext (by simpa using congrArg Fin.val h)

theorem castPos_ne_zero {J : Nat} (ΔJ : Nat) {j : Fin (J + 1)} (hj : j ≠ 0) :
    castPos ΔJ j ≠ (0 : Fin (J + ΔJ + 1)) :=
  fun e => hj ((castPos_eq_zero_iff ΔJ).mp e)

theorem natPos_ne_zero (J : Nat) {ΔJ : Nat} (m : Fin ΔJ) :
    natPos J m ≠ (0 : Fin (J + ΔJ + 1)) := by
  intro e
  have := congrArg Fin.val e
  simp at this

theorem natPos_ne_castPos {J : Nat} {ΔJ : Nat} (m : Fin ΔJ) (i : Fin (J + 1)) :
    natPos J m ≠ castPos ΔJ i := by
  intro e
  have := congrArg Fin.val e
  simp only [val_natPos, val_castPos] at this
  have := i.isLt
  omega

/-- Embed a `J`-site position bit-vector into `J + ΔJ` sites by padding new bits with `0`. -/
def embedPosVec {J : Nat} (ΔJ : Nat) (p : PosReg J) : PosReg (J + ΔJ) :=
  fun i => if h : i.val < J + 1 then p ⟨i.val, h⟩ else 0

/-- Embed `Basis (posPorts J)` into `Basis (posPorts (J + ΔJ))`. -/
def embedPosBasis {J : Nat} (ΔJ : Nat) (b : Basis (posPorts J)) : Basis (posPorts (J + ΔJ)) :=
  posToBasis (embedPosVec ΔJ (basisToPos b))

/-- Test whether all `ΔJ` appended position bits (`J + 1 .. J + ΔJ`) are `0`. -/
def isOldPos {J : Nat} (ΔJ : Nat) (b : Basis (posPorts (J + ΔJ))) : Bool :=
  (finAll ΔJ).all (fun m => getBit b (natPos J m) == 0)

/-- Project `Basis (posPorts (J + ΔJ))` onto its first `J + 1` position bits. -/
def projOldPos {J : Nat} (ΔJ : Nat) (b : Basis (posPorts (J + ΔJ))) : Basis (posPorts J) :=
  posToBasis (fun i : Fin (J + 1) => getBit b (castPos ΔJ i))

theorem getBit_embedPosBasis_castPos {J : Nat} (ΔJ : Nat) (b : Basis (posPorts J))
    (i : Fin (J + 1)) :
    getBit (embedPosBasis ΔJ b) (castPos ΔJ i) = getBit b i := by
  simp only [getBit, embedPosBasis, basisToPos_posToBasis, embedPosVec]
  have hi : (castPos ΔJ i).val < J + 1 := i.isLt
  simp only [hi, dite_true]
  rfl

theorem getBit_embedPosBasis_natPos {J : Nat} (ΔJ : Nat) (b : Basis (posPorts J))
    (m : Fin ΔJ) :
    getBit (embedPosBasis ΔJ b) (natPos J m) = 0 := by
  simp only [getBit, embedPosBasis, basisToPos_posToBasis, embedPosVec]
  have hm : ¬ (natPos J m).val < J + 1 := by simp only [val_natPos]; omega
  simp only [hm, dite_false]

theorem isOldPos_embedPosBasis {J : Nat} (ΔJ : Nat) (b : Basis (posPorts J)) :
    isOldPos ΔJ (embedPosBasis ΔJ b) = true := by
  simp only [isOldPos, List.all_eq_true]
  intro m _
  simp [getBit_embedPosBasis_natPos]

theorem projOldPos_embedPosBasis {J : Nat} (ΔJ : Nat) (b : Basis (posPorts J)) :
    projOldPos ΔJ (embedPosBasis ΔJ b) = b := by
  apply basisToPos_injective
  funext i
  simp only [projOldPos, basisToPos_posToBasis]
  exact getBit_embedPosBasis_castPos ΔJ b i

theorem embedPosBasis_projOldPos {J : Nat} (ΔJ : Nat) {b : Basis (posPorts (J + ΔJ))}
    (hb : isOldPos ΔJ b = true) :
    embedPosBasis ΔJ (projOldPos ΔJ b) = b := by
  apply basisToPos_injective
  funext i
  simp only [embedPosBasis, basisToPos_posToBasis, embedPosVec, projOldPos, getBit]
  by_cases hi : i.val < J + 1
  · simp only [hi, dite_true]
    exact congrArg (basisToPos b) (Fin.ext rfl)
  · simp only [hi, dite_false]
    have hge : J + 1 ≤ i.val := Nat.le_of_not_lt hi
    have hm : i.val - (J + 1) < ΔJ := by have := i.isLt; omega
    have hall := List.all_eq_true.mp hb ⟨i.val - (J + 1), hm⟩ (mem_finAll _)
    simp only [beq_iff_eq, getBit] at hall
    have heq : natPos J ⟨i.val - (J + 1), hm⟩ = i := Fin.ext (by simp; omega)
    rw [heq] at hall
    exact hall.symm

theorem embedPosBasis_oneHot {J : Nat} (ΔJ : Nat) (k : Fin (J + 1)) :
    embedPosBasis ΔJ (oneHotBasis k) = oneHotBasis (castPos ΔJ k) := by
  apply basisToPos_injective
  funext i
  simp only [embedPosBasis, oneHotBasis, basisToPos_posToBasis, embedPosVec, oneHotVec]
  by_cases hi : i.val < J + 1
  · simp only [hi, dite_true]
    by_cases h1 : (⟨i.val, hi⟩ : Fin (J + 1)) = k <;> by_cases h2 : i = castPos ΔJ k
    · simp only [h2, val_castPos, Fin.eta, ite_true]
    · exfalso; apply h2; apply Fin.ext; simpa using congrArg Fin.val h1
    · exfalso; apply h1; apply Fin.ext; simpa using congrArg Fin.val h2
    · simp only [h1, h2, ite_false]
  · simp only [hi, dite_false]
    have hne : i ≠ castPos ΔJ k := fun e => hi (e ▸ k.isLt)
    simp [hne]

theorem isOldPos_oneHot_iff {J : Nat} (ΔJ : Nat) (k : Fin (J + ΔJ + 1)) :
    isOldPos ΔJ (oneHotBasis k) = true ↔ k.val < J + 1 := by
  simp only [isOldPos, List.all_eq_true, beq_iff_eq, getBit_oneHotBasis]
  constructor
  · intro h
    by_cases hk : k.val < J + 1
    · exact hk
    · have hm : k.val - (J + 1) < ΔJ := by have := k.isLt; omega
      have h' := h ⟨k.val - (J + 1), hm⟩ (mem_finAll _)
      have heq : natPos J ⟨k.val - (J + 1), hm⟩ = k := Fin.ext (by simp; omega)
      rw [heq] at h'
      simp at h'
  · intro hk m _
    have hne : natPos J m ≠ k := fun e => by
      have := congrArg Fin.val e
      simp at this
      omega
    simp [hne]

theorem isOldPos_swapBit0_iff {J : Nat} (ΔJ : Nat) (j : Fin (J + 1))
    (b : Basis (posPorts (J + ΔJ))) :
    isOldPos ΔJ (swapBit0 (castPos ΔJ j) b) = isOldPos ΔJ b := by
  have hbit : ∀ m : Fin ΔJ,
      getBit (swapBit0 (castPos ΔJ j) b) (natPos J m) = getBit b (natPos J m) := by
    intro m
    simp only [getBit, swapBit0, basisToPos_posToBasis, swap0]
    simp [natPos_ne_zero J m, natPos_ne_castPos m j]
  simp [isOldPos, hbit]

theorem projOldPos_swapBit0 {J : Nat} (ΔJ : Nat) (j : Fin (J + 1))
    (b : Basis (posPorts (J + ΔJ))) :
    projOldPos ΔJ (swapBit0 (castPos ΔJ j) b) = swapBit0 j (projOldPos ΔJ b) := by
  apply basisToPos_injective
  funext i
  simp only [projOldPos, getBit, swapBit0, basisToPos_posToBasis, swap0]
  by_cases hi0 : i = 0
  · subst hi0; simp
  · have hi0' : castPos ΔJ i ≠ 0 := castPos_ne_zero ΔJ hi0
    by_cases hij : i = j
    · subst hij; simp [hi0, hi0']
    · have hij' : castPos ΔJ i ≠ castPos ΔJ j := fun e => hij ((castPos_inj ΔJ).mp e)
      simp [hi0, hi0', hij, hij']

theorem getBit_projOldPos_zero {J : Nat} (ΔJ : Nat) (b : Basis (posPorts (J + ΔJ))) :
    getBit (projOldPos ΔJ b) 0 = getBit b 0 := by
  simp [projOldPos, getBit, basisToPos_posToBasis]

/-! ## State embedding and lifting of old instructions -/

section Embed
variable {K : Type} [Lean.Grind.CommRing K] {J : Nat} {data env : Ports}

/-- Two one-hot state vectors with identical sectors on all `k : Fin (J + 1)` are equal. -/
theorem eq_of_inOneHot {v w : Vec K (posPorts J ++ data)}
    (hv : InOneHot v) (hw : InOneHot w)
    (hs : ∀ k : Fin (J + 1), sector v k = sector w k) : v = w := by
  ext pd
  rw [← Basis.append_split pd]
  by_cases hoh : IsOneHotB (Basis.split pd).1
  · obtain ⟨k, hk⟩ := (isOneHotB_iff_exists _).mp hoh
    rw [hk]
    have hsk := congrArg (fun m : Vec K data => m (Basis.split pd).2 ()) (hs k)
    simpa only [sector_apply] using hsk
  · rw [hv _ _ hoh, hw _ _ hoh]

/-- Embed a state on `posPorts J ++ data` into `posPorts (J + ΔJ) ++ (data ++ env)`
by setting the `ΔJ` new position bits to `|0⟩` and the new environment wires to `|e₀⟩`. -/
def embedState (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data)) :
    Vec K (posPorts (J + ΔJ) ++ (data ++ env)) :=
  fun pde _ =>
    let (p', de') := Basis.split pde
    let (d', e') := Basis.split de'
    if isOldPos ΔJ p' = true ∧ e' = e₀ then
      v (Basis.append (projOldPos ΔJ p') d') ()
    else 0

theorem embedState_apply (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data))
    (p' : Basis (posPorts (J + ΔJ))) (d' : Basis data) (e' : Basis env) :
    embedState ΔJ e₀ v (Basis.append p' (Basis.append d' e')) () =
      if isOldPos ΔJ p' = true ∧ e' = e₀ then
        v (Basis.append (projOldPos ΔJ p') d') ()
      else 0 := by
  simp [embedState]

theorem embedState_inOneHot (ΔJ : Nat) (e₀ : Basis env) {v : Vec K (posPorts J ++ data)}
    (hv : InOneHot v) : InOneHot (embedState ΔJ e₀ v) := by
  intro p' de' hp'
  rw [← Basis.append_split de', embedState_apply]
  split
  · next h =>
    apply hv
    intro hoh
    apply hp'
    rcases hoh with ⟨k, hk⟩
    have hp_eq : projOldPos ΔJ p' = oneHotBasis k :=
      basisToPos_injective (hk.trans (basisToPos_posToBasis_eq _).symm)
    have h' := embedPosBasis_projOldPos ΔJ h.1
    rw [hp_eq, embedPosBasis_oneHot] at h'
    rw [← h']
    exact isOneHotB_oneHotBasis _
  · rfl

theorem sector_embedState_old (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data))
    (k : Fin (J + 1)) :
    sector (embedState ΔJ e₀ v) (castPos ΔJ k) = sector v k ⊗ₖ Mat.ket e₀ := by
  ext de
  rw [← Basis.append_split de, sector_apply, embedState_apply]
  have h0 : () = Basis.append (xs := []) (ys := []) () () := rfl
  conv => rhs; rw [h0]; simp only [Mat.kron_apply_append, Mat.ket_apply]
  have hold : isOldPos ΔJ (oneHotBasis (castPos ΔJ k)) = true :=
    (isOldPos_oneHot_iff ΔJ (castPos ΔJ k)).mpr k.isLt
  have hproj : projOldPos ΔJ (oneHotBasis (castPos ΔJ k)) = oneHotBasis k := by
    rw [← embedPosBasis_oneHot, projOldPos_embedPosBasis]
  by_cases he : (Basis.split de).2 = e₀
  · simp [hold, he, hproj, sector_apply]
  · simp [hold, he]

theorem sector_embedState_zero (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data)) :
    sector (embedState ΔJ e₀ v) 0 = sector v 0 ⊗ₖ Mat.ket e₀ := by
  have hz : (0 : Fin (J + ΔJ + 1)) = castPos ΔJ 0 := rfl
  rw [hz]
  exact sector_embedState_old ΔJ e₀ v 0

theorem sector_embedState_new (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data))
    (m : Fin ΔJ) :
    sector (embedState ΔJ e₀ v) (natPos J m) = Mat.zero := by
  ext de
  rw [← Basis.append_split de, sector_apply, embedState_apply, Mat.zero_apply]
  have hnot : ¬ isOldPos ΔJ (oneHotBasis (natPos J m)) = true := by
    rw [isOldPos_oneHot_iff]
    simp
  simp [hnot]

theorem sector_embedState_ge (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data))
    {k : Fin (J + ΔJ + 1)} (hk : J + 1 ≤ k.val) :
    sector (embedState ΔJ e₀ v) k = Mat.zero := by
  have hm : k.val - (J + 1) < ΔJ := by have := k.isLt; omega
  have heq : k = natPos J ⟨k.val - (J + 1), hm⟩ := Fin.ext (by simp; omega)
  rw [heq]
  exact sector_embedState_new ΔJ e₀ v _

/-- Lift a guard predicate on `data` to `data ++ env` (ignoring `env`). -/
def liftGuard (g : Basis data → Bool) : Basis (data ++ env) → Bool :=
  fun de => g (Basis.split de).1

/-- Lift an instruction from `(J, data)` to `(J + ΔJ, data ++ env)`. -/
def liftInstr (ΔJ : Nat) : ClockInstr K J data → ClockInstr K (J + ΔJ) (data ++ env)
  | .gate G => .gate (G ⊗ₖ Mat.id env)
  | .wait j hj g => .wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)

private theorem ctrlRun_embedState_coord (ΔJ : Nat) (e₀ : Basis env) (G : Mat K data data)
    (v : Vec K (posPorts J ++ data))
    (p' : Basis (posPorts (J + ΔJ))) (d' : Basis data) (e' : Basis env) :
    (ctrlRun (J := J + ΔJ) (G ⊗ₖ Mat.id env) ⬝ embedState ΔJ e₀ v)
        (Basis.append p' (Basis.append d' e')) () =
      embedState ΔJ e₀ (ctrlRun G ⬝ v) (Basis.append p' (Basis.append d' e')) () := by
  rw [ctrlRun_mul_apply, embedState_apply]
  by_cases hbit : getBit p' 0 = 1
  · simp only [hbit, ite_true]
    rw [bsum_append]
    have hsum_e : ∀ d : Basis data,
        bsum env (fun e => (G ⊗ₖ Mat.id env) (Basis.append d' e') (Basis.append d e) *
          embedState ΔJ e₀ v (Basis.append p' (Basis.append d e)) ()) =
        if isOldPos ΔJ p' = true ∧ e' = e₀ then
          G d' d * v (Basis.append (projOldPos ΔJ p') d) ()
        else 0 := by
      intro d
      by_cases hp : isOldPos ΔJ p' = true
      · have ee : ∀ e : Basis env,
            (G ⊗ₖ Mat.id env) (Basis.append d' e') (Basis.append d e) *
              embedState ΔJ e₀ v (Basis.append p' (Basis.append d e)) () =
            if e = e₀ then (if e' = e₀ then G d' d * v (Basis.append (projOldPos ΔJ p') d) () else 0)
            else 0 := by
          intro e
          rw [Mat.kron_apply_append, Mat.id_apply, embedState_apply]
          by_cases he : e = e₀
          · rw [he]
            simp only [hp, true_and, ite_true]
            by_cases he' : e' = e₀ <;> simp [he']
          · simp [hp, he]
        rw [bsum_congr ee, bsum_ite_eq]
        by_cases he' : e' = e₀ <;> simp [hp, he']
      · have ee : ∀ e : Basis env,
            (G ⊗ₖ Mat.id env) (Basis.append d' e') (Basis.append d e) *
              embedState ΔJ e₀ v (Basis.append p' (Basis.append d e)) () = 0 := by
          intro e
          rw [embedState_apply]
          simp [hp]
        rw [bsum_congr ee, bsum_zero]
        simp [hp]
    rw [bsum_congr hsum_e]
    rw [embedState_apply]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · have hlhs : (bsum data fun d =>
          if isOldPos ΔJ p' = true ∧ e' = e₀ then
            G d' d * v (Basis.append (projOldPos ΔJ p') d) ()
          else 0) =
          bsum data fun d => G d' d * v (Basis.append (projOldPos ΔJ p') d) () := by
        apply bsum_congr; intro d; simp [hcond]
      have hbit' : getBit (projOldPos ΔJ p') 0 = 1 := by
        rw [getBit_projOldPos_zero]; exact hbit
      rw [hlhs, ctrlRun_mul_apply]
      simp [hcond, hbit']
    · simp [hcond]
  · simp only [hbit, ite_false]
    rw [embedState_apply]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · have hzero : ¬ getBit (projOldPos ΔJ p') 0 = 1 := by
        rw [getBit_projOldPos_zero]; exact hbit
      rw [ctrlRun_mul_apply]
      simp [hcond, hzero]
    · simp [hcond]

theorem ctrlRun_embedState (ΔJ : Nat) (e₀ : Basis env) (G : Mat K data data)
    (v : Vec K (posPorts J ++ data)) :
    ctrlRun (J := J + ΔJ) (G ⊗ₖ Mat.id env) ⬝ embedState ΔJ e₀ v =
      embedState ΔJ e₀ (ctrlRun G ⬝ v) := by
  ext pde
  rw [← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  exact ctrlRun_embedState_coord ΔJ e₀ G v _ _ _

theorem waitGate_embedState (ΔJ : Nat) (e₀ : Basis env) (j : Fin (J + 1))
    (g : Basis data → Bool) (v : Vec K (posPorts J ++ data)) :
    waitGate (J := J + ΔJ) (castPos ΔJ j) (liftGuard g) ⬝ embedState ΔJ e₀ v =
      embedState ΔJ e₀ (waitGate j g ⬝ v) := by
  ext pde
  rw [← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  let p' := (Basis.split pde).1
  let d' := (Basis.split (Basis.split pde).2).1
  let e' := (Basis.split (Basis.split pde).2).2
  change (waitGate (castPos ΔJ j) (liftGuard g) ⬝ embedState ΔJ e₀ v)
      (Basis.append p' (Basis.append d' e')) () =
    embedState ΔJ e₀ (waitGate j g ⬝ v) (Basis.append p' (Basis.append d' e')) ()
  rw [waitGate_mul_apply, embedState_apply]
  simp only [liftGuard, Basis.split_append]
  cases hg : g d'
  · simp only [Bool.false_eq_true, ite_false, embedState_apply]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · simp [hcond, waitGate_mul_apply, hg]
    · simp [hcond]
  · simp only [ite_true, embedState_apply, isOldPos_swapBit0_iff, projOldPos_swapBit0]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · simp [hcond, waitGate_mul_apply, hg]
    · simp [hcond]

theorem applyList_liftInstr_embedState (ΔJ : Nat) (e₀ : Basis env)
    (L : List (ClockInstr K J data)) (v : Vec K (posPorts J ++ data)) :
    ClockInstr.applyList (L.map (liftInstr ΔJ)) (embedState ΔJ e₀ v) =
      embedState ΔJ e₀ (ClockInstr.applyList L v) := by
  induction L generalizing v with
  | nil => rfl
  | cons instr L ih =>
    cases instr with
    | gate G =>
      simp only [List.map_cons, ClockInstr.applyList, ClockInstr.mat, liftInstr]
      rw [ctrlRun_embedState, ih]
    | wait j hj g =>
      simp only [List.map_cons, ClockInstr.applyList, ClockInstr.mat, liftInstr]
      rw [waitGate_embedState, ih]

theorem projPending_embedState (ΔJ : Nat) (e₀ : Basis env) (v : Vec K (posPorts J ++ data)) :
    projPending (embedState ΔJ e₀ v) = embedState ΔJ e₀ (projPending v) := by
  ext pde
  rw [← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  let p' := (Basis.split pde).1
  let d' := (Basis.split (Basis.split pde).2).1
  let e' := (Basis.split (Basis.split pde).2).2
  change projPending (embedState ΔJ e₀ v) (Basis.append p' (Basis.append d' e')) () =
    embedState ΔJ e₀ (projPending v) (Basis.append p' (Basis.append d' e')) ()
  rw [projPending_apply, embedState_apply]
  by_cases hbit : getBit p' 0 = 0
  · simp only [hbit, ite_true, embedState_apply]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · simp only [hcond, ite_true, projPending_apply, getBit_projOldPos_zero, hbit, ite_true]
    · simp [hcond]
  · simp only [hbit, ite_false, embedState_apply]
    by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
    · have hzero : ¬ getBit (projOldPos ΔJ p') 0 = 0 := by
        rw [getBit_projOldPos_zero]; exact hbit
      simp only [hcond, projPending_apply]
      simp [hzero]
    · simp [hcond]

private theorem initRun_embedState_coord (ΔJ : Nat) (e₀ : Basis env) (v₀ : Vec K data)
    (p' : Basis (posPorts (J + ΔJ))) (d' : Basis data) (e' : Basis env) :
    initRun (J := J + ΔJ) (v₀ ⊗ₖ Mat.ket e₀) (Basis.append p' (Basis.append d' e')) () =
      embedState ΔJ e₀ (initRun v₀) (Basis.append p' (Basis.append d' e')) () := by
  have hu : () = Basis.append (xs := []) (ys := []) () () := rfl
  have hu3 : () = Basis.append (xs := []) (ys := []) () (Basis.append (xs := []) (ys := []) () ()) := rfl
  conv => lhs; rw [hu3]; simp only [initRun, Mat.kron_apply_append, Mat.ket_apply]
  rw [embedState_apply]
  by_cases hcond : isOldPos ΔJ p' = true ∧ e' = e₀
  · simp only [hcond, ite_true]
    conv => rhs; rw [hu]; simp only [initRun, Mat.kron_apply_append, Mat.ket_apply]
    by_cases hp0 : p' = oneHotBasis 0
    · rw [hp0]
      have hproj : projOldPos ΔJ (oneHotBasis (0 : Fin (J + ΔJ + 1))) = oneHotBasis 0 := by
        rw [← castPos_zero ΔJ, ← embedPosBasis_oneHot, projOldPos_embedPosBasis]
      simp [hproj]
    · have hproj : projOldPos ΔJ p' ≠ oneHotBasis 0 := by
        intro e
        apply hp0
        have := embedPosBasis_projOldPos ΔJ hcond.1
        rw [e, embedPosBasis_oneHot, castPos_zero] at this
        exact this.symm
      simp [hp0, hproj]
  · simp only [hcond, ite_false]
    by_cases hp0 : p' = oneHotBasis 0
    · rw [hp0] at hcond ⊢
      have hold : isOldPos ΔJ (oneHotBasis (0 : Fin (J + ΔJ + 1))) = true := by
        rw [isOldPos_oneHot_iff]; exact Nat.zero_lt_succ _
      have he : e' ≠ e₀ := fun e => hcond ⟨hold, e⟩
      simp [he]
    · simp [hp0]

theorem initRun_embedState (ΔJ : Nat) (e₀ : Basis env) (v₀ : Vec K data) :
    initRun (J := J + ΔJ) (v₀ ⊗ₖ Mat.ket e₀) = embedState ΔJ e₀ (initRun v₀) := by
  ext pde
  rw [← Basis.append_split pde, ← Basis.append_split (Basis.split pde).2]
  exact initRun_embedState_coord ΔJ e₀ v₀ _ _ _

end Embed

/-! ## Unfolding trees, Earliest Arrival, and Unfolding Preservation -/

section Tree
variable {K : Type} [Lean.Grind.CommRing K] {J : Nat} {data : Ports}

/-- Hierarchical instruction tree produced by unfolding `while` loops:
`waitFrontier j hj g` is an unexpanded frontier wait;
`waitExpanded j hj g body` is the retained wait followed by `guard_g(body)`. -/
inductive UnfoldTree (K : Type) [Lean.Grind.CommRing K] (J : Nat) (data : Ports) where
  | leaf (gates : List (Mat K data data))
  | seq (left right : UnfoldTree K J data)
  | waitFrontier (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)
  | waitExpanded (j : Fin (J + 1)) (hj : j ≠ 0) (g : Basis data → Bool)
      (body : UnfoldTree K J data)

namespace UnfoldTree

/-- Flatten an unfolding tree into an instruction list in left-to-right execution order. -/
def flatten : UnfoldTree K J data → List (ClockInstr K J data)
  | .leaf gs => gs.map .gate
  | .seq l r => flatten l ++ flatten r
  | .waitFrontier j hj g => [.wait j hj g]
  | .waitExpanded j hj g t => [.wait j hj g] ++ flatten t

/-- Every gate and wait inside `t` respects the enclosing guard `g`
(`GuardFixed` for gates, `g' ≤ g` for waits). -/
def AllGuardedBy (g : Basis data → Bool) : UnfoldTree K J data → Prop
  | .leaf gs => ∀ G ∈ gs, GuardFixed G g
  | .seq l r => AllGuardedBy g l ∧ AllGuardedBy g r
  | .waitFrontier _ _ g' => ∀ d, g' d = true → g d = true
  | .waitExpanded _ _ g' t => (∀ d, g' d = true → g d = true) ∧ AllGuardedBy g' t

/-- Every expanded body in `t` respects its wait node's guard. -/
def WellGuarded : UnfoldTree K J data → Prop
  | .leaf _ => True
  | .seq l r => WellGuarded l ∧ WellGuarded r
  | .waitFrontier _ _ _ => True
  | .waitExpanded _ _ g t => AllGuardedBy g t ∧ WellGuarded t

/-- Every unexpanded frontier wait in `t` sits at nesting depth ≥ `d`. -/
def MinFrontierDepth : Nat → UnfoldTree K J data → Prop
  | 0, _ => True
  | _ + 1, .leaf _ => True
  | d, .seq l r => MinFrontierDepth d l ∧ MinFrontierDepth d r
  | d + 1, .waitFrontier _ _ _ => d = 0
  | d + 1, .waitExpanded _ _ _ t => MinFrontierDepth d t

/-- A wait `(j, g)` appears in `t` at nesting depth `d` (`d ≥ 1`). -/
inductive SiteAtDepth : Nat → Fin (J + 1) → (Basis data → Bool) → UnfoldTree K J data → Prop
  | seqL {d j g l r} : SiteAtDepth d j g l → SiteAtDepth d j g (.seq l r)
  | seqR {d j g l r} : SiteAtDepth d j g r → SiteAtDepth d j g (.seq l r)
  | frontier {j hj g} : SiteAtDepth 1 j g (.waitFrontier j hj g)
  | expandedHere {j hj g t} : SiteAtDepth 1 j g (.waitExpanded j hj g t)
  | inside {d j g j0 hj0 g0 t} : SiteAtDepth d j g t →
      SiteAtDepth (d + 1) j g (.waitExpanded j0 hj0 g0 t)

theorem SiteAtDepth.pos {d : Nat} {j : Fin (J + 1)} {g : Basis data → Bool}
    {t : UnfoldTree K J data} (h : SiteAtDepth d j g t) : d ≥ 1 := by
  induction h with
  | seqL _ ih => exact ih
  | seqR _ ih => exact ih
  | frontier => exact Nat.le_refl 1
  | expandedHere => exact Nat.le_refl 1
  | inside _ ih => exact Nat.le_trans ih (Nat.le_succ _)

/-- Lifting an unfolding tree from `(J, data)` to `(J + ΔJ, data ++ env)`. -/
def lift {env : Ports} (ΔJ : Nat) :
    UnfoldTree K J data → UnfoldTree K (J + ΔJ) (data ++ env)
  | .leaf gs => .leaf (gs.map (· ⊗ₖ Mat.id env))
  | .seq l r => .seq (lift ΔJ l) (lift ΔJ r)
  | .waitFrontier j hj g =>
      .waitFrontier (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)
  | .waitExpanded j hj g t =>
      .waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) (lift ΔJ t)

theorem flatten_lift {env : Ports} (ΔJ : Nat) (t : UnfoldTree K J data) :
    flatten (lift ΔJ (env := env) t) = (flatten t).map (liftInstr ΔJ) := by
  induction t with
  | leaf gs =>
    simp [lift, flatten, liftInstr, List.map_map]
  | seq l r ihl ihr =>
    simp [lift, flatten, List.map_append, ihl, ihr]
  | waitFrontier j hj g => rfl
  | waitExpanded j hj g b ih =>
    simp only [lift, flatten, List.singleton_append, List.map_cons, liftInstr]
    congr 1

end UnfoldTree

/-! ### Auxiliary guard-monotonicity and segment identity lemmas -/

theorem guardProj_sub_zero {g' g₀ : Basis data → Bool} (hle : ∀ d, g' d = true → g₀ d = true)
    {v : Vec K data} (hv : guardProj g₀ ⬝ v = Mat.zero) :
    guardProj g' ⬝ v = Mat.zero := by
  ext d
  rw [guardProj_mul_apply, Mat.zero_apply]
  by_cases hg' : g' d = true
  · have hg0 : g₀ d = true := hle d hg'
    have h := congrArg (fun m : Vec K data => m d ()) hv
    rw [guardProj_mul_apply, hg0, Mat.zero_apply] at h
    simp only [ite_true] at h
    simp [hg', h]
  · simp [hg']

theorem guardFixed_mono {G : Mat K data data} {g' g₀ : Basis data → Bool}
    (hle : ∀ d, g' d = true → g₀ d = true) (hG : GuardFixed G g') :
    GuardFixed G g₀ := by
  constructor
  · intro d' d hd
    have hd' : g' d = false := Bool.eq_false_iff.mpr fun e => by
      have := hle d e; rw [this] at hd; contradiction
    exact hG.1 d' d hd'
  · intro d' d hd hd'
    have hd'_f : g' d' = false := Bool.eq_false_iff.mpr fun e => by
      have := hle d' e; rw [this] at hd'; contradiction
    by_cases hg'd : g' d = true
    · exact hG.2 d' d hg'd hd'_f
    · have hg'df : g' d = false := Bool.eq_false_iff.mpr hg'd
      have hne : d' ≠ d := fun e => by rw [e, hd] at hd'; contradiction
      rw [hG.1 d' d hg'df]
      simp [hne]

theorem allGuardedBy_wellGuarded {g : Basis data → Bool} {t : UnfoldTree K J data}
    (ht : UnfoldTree.AllGuardedBy g t) : UnfoldTree.WellGuarded t := by
  induction t generalizing g with
  | leaf _ => trivial
  | seq l r ihl ihr => exact ⟨ihl ht.1, ihr ht.2⟩
  | waitFrontier _ _ _ => trivial
  | waitExpanded j hj g' b ih => exact ⟨ht.2, ih ht.2⟩

theorem allGuardedBy_true (t : UnfoldTree K J data) (hWG : UnfoldTree.WellGuarded t) :
    UnfoldTree.AllGuardedBy (fun _ => true) t := by
  induction t with
  | leaf gs =>
    intro G _
    constructor
    · intro d' d h; simp at h
    · intro d' d _ h'; simp at h'
  | seq l r ihl ihr => exact ⟨ihl hWG.1, ihr hWG.2⟩
  | waitFrontier _ _ _ => intro _ _; rfl
  | waitExpanded _ _ _ _ _ => exact ⟨fun _ _ => rfl, hWG.1⟩

/-- Off-guard invariance across any `AllGuardedBy g₀ t` segment when `P_{g₀} a_in(r) = 0`
for all `r < bound`:
for all `r < bound`, `aAfter L (p₁ ++ flatten t) v₀ r = aAfter L p₁ v₀ r` (so `P_{g₀} a = 0`
persists) and every wait site `k` inside `t` has empty wait slot at the end of round `r`. -/
theorem offGuard_segment (L p₁ p₂ : List (ClockInstr K J data))
    (g₀ : Basis data → Bool) (t : UnfoldTree K J data)
    (hL : L = p₁ ++ UnfoldTree.flatten t ++ p₂)
    (hNodup : ClockInstr.DistinctSites L)
    (hGuard : UnfoldTree.AllGuardedBy g₀ t)
    (v₀ : Vec K data) (bound : Nat)
    (hIn : ∀ r, r < bound →
      guardProj g₀ ⬝ ClockInstr.aAfter L p₁ v₀ r = Mat.zero) :
    ∀ r, r < bound →
      ClockInstr.aAfter L (p₁ ++ UnfoldTree.flatten t) v₀ r =
        ClockInstr.aAfter L p₁ v₀ r ∧
      (∀ k ∈ ClockInstr.waitSites (UnfoldTree.flatten t),
        sector (ClockInstr.stateAfter L L v₀ r) k = Mat.zero) := by
  induction t generalizing p₁ p₂ g₀ with
  | leaf gs =>
    have hgates : ∀ (qs : List (Mat K data data)) (p₁' p₂' : List (ClockInstr K J data))
        (hG : ∀ G ∈ qs, GuardFixed G g₀) (r : Nat)
        (hr : guardProj g₀ ⬝ ClockInstr.aAfter L p₁' v₀ r = Mat.zero),
        ClockInstr.aAfter L (p₁' ++ qs.map (ClockInstr.gate (K := K) (J := J))) v₀ r =
          ClockInstr.aAfter L p₁' v₀ r := by
      intro qs
      induction qs with
      | nil => intro _ _ _ _ _; simp
      | cons G qs ihqs =>
        intro p₁' p₂' hG r hr
        have hstep : ClockInstr.aAfter L (p₁' ++ [.gate G]) v₀ r =
            ClockInstr.aAfter L p₁' v₀ r := by
          rw [ClockInstr.aAfter_gate]
          exact guardFixed_mul_offGuard G g₀ (hG G (by simp)) _ hr
        have h1 : p₁' ++ (G :: qs).map (ClockInstr.gate (K := K) (J := J)) =
            (p₁' ++ [ClockInstr.gate G]) ++ qs.map (ClockInstr.gate (K := K) (J := J)) := by
          simp [List.append_assoc]
        have h2 := ihqs (p₁' ++ [ClockInstr.gate G]) p₂' (fun H hH => hG H (by simp [hH])) r
          (by rw [hstep]; exact hr)
        rw [h1, h2, hstep]
    intro r hr
    refine ⟨hgates gs p₁ p₂ hGuard r (hIn r hr), fun k hk => ?_⟩
    exfalso
    have hws : ∀ qs : List (Mat K data data),
        ClockInstr.waitSites (qs.map (ClockInstr.gate (K := K) (J := J))) = [] := by
      intro qs
      induction qs with
      | nil => rfl
      | cons _ _ ihq => simp [ihq]
    rw [UnfoldTree.flatten, hws gs] at hk
    exact (List.mem_nil_iff k).mp hk
  | seq l r ihl ihr =>
    have hLl : L = p₁ ++ UnfoldTree.flatten l ++ (UnfoldTree.flatten r ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hl := ihl p₁ (UnfoldTree.flatten r ++ p₂) g₀ hLl hGuard.1 hIn
    have hLr : L = (p₁ ++ UnfoldTree.flatten l) ++ UnfoldTree.flatten r ++ p₂ := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hInR : ∀ r', r' < bound →
        guardProj g₀ ⬝ ClockInstr.aAfter L (p₁ ++ UnfoldTree.flatten l) v₀ r' = Mat.zero := by
      intro r' hr'
      rw [(hl r' hr').1]
      exact hIn r' hr'
    have hr := ihr (p₁ ++ UnfoldTree.flatten l) p₂ g₀ hLr hGuard.2 hInR
    intro r' hr'
    have hcat : p₁ ++ UnfoldTree.flatten (.seq l r) =
        (p₁ ++ UnfoldTree.flatten l) ++ UnfoldTree.flatten r := by
      simp [UnfoldTree.flatten, List.append_assoc]
    rw [hcat, (hr r' hr').1, (hl r' hr').1]
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [UnfoldTree.flatten, ClockInstr.waitSites_append, List.mem_append] at hk
    rcases hk with hkl | hkr
    · exact (hl r' hr').2 k hkl
    · exact (hr r' hr').2 k hkr
  | waitFrontier j hj g =>
    have hLw : L = p₁ ++ [.wait j hj g] ++ p₂ := by simpa [UnfoldTree.flatten] using hL
    have hrec := ClockInstr.swapClock_recurrence L p₁ p₂ j hj g hLw hNodup v₀
    intro r hr
    have hPa : ∀ r', r' < bound →
        guardProj g ⬝ ClockInstr.aAfter L p₁ v₀ r' = Mat.zero :=
      fun r' hr' => guardProj_sub_zero hGuard (hIn r' hr')
    have ha_eq : ClockInstr.aAfter L (p₁ ++ UnfoldTree.flatten (.waitFrontier j hj g)) v₀ r =
        ClockInstr.aAfter L p₁ v₀ r := by
      simp only [UnfoldTree.flatten]
      cases r with
      | zero =>
        rw [(hrec 0).2.2.1 rfl, guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul,
          hPa 0 hr]
        ext d; simp [Mat.add_apply, Mat.smul_apply]
      | succ r' =>
        have hr'' : r' < bound := Nat.lt_trans (Nat.lt_succ_self r') hr
        rw [(hrec (r' + 1)).2.2.2 r' rfl, hPa r' hr'', Mat.add_zero,
          guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul, hPa (r' + 1) hr]
        ext d; simp [Mat.add_apply, Mat.smul_apply]
    refine ⟨ha_eq, fun k hk => ?_⟩
    simp only [UnfoldTree.flatten, ClockInstr.waitSites_wait] at hk
    have hk_eq : k = j := by simpa [ClockInstr.waitSites] using hk
    subst hk_eq
    rw [(hrec r).2.1, hPa r hr]
  | waitExpanded j hj g b ih =>
    obtain ⟨hle, hbody⟩ := hGuard
    have hLw : L = p₁ ++ [.wait j hj g] ++ (UnfoldTree.flatten b ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hrec := ClockInstr.swapClock_recurrence L p₁ (UnfoldTree.flatten b ++ p₂)
      j hj g hLw hNodup v₀
    have hPa : ∀ r', r' < bound →
        guardProj g ⬝ ClockInstr.aAfter L p₁ v₀ r' = Mat.zero :=
      fun r' hr' => guardProj_sub_zero hle (hIn r' hr')
    have hwait_eq : ∀ r', r' < bound →
        ClockInstr.aAfter L (p₁ ++ [.wait j hj g]) v₀ r' =
          ClockInstr.aAfter L p₁ v₀ r' := by
      intro r' hr'
      cases r' with
      | zero =>
        rw [(hrec 0).2.2.1 rfl, guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul,
          hPa 0 hr']
        ext d; simp [Mat.add_apply, Mat.smul_apply]
      | succ r'' =>
        have hr''' : r'' < bound := Nat.lt_trans (Nat.lt_succ_self r'') hr'
        rw [(hrec (r'' + 1)).2.2.2 r'' rfl, hPa r'' hr''', Mat.add_zero,
          guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul, hPa (r'' + 1) hr']
        ext d; simp [Mat.add_apply, Mat.smul_apply]
    have hLb : L = (p₁ ++ [.wait j hj g]) ++ UnfoldTree.flatten b ++ p₂ := by
      simpa [List.append_assoc] using hLw
    have hInb : ∀ r', r' < bound →
        guardProj g ⬝ ClockInstr.aAfter L (p₁ ++ [.wait j hj g]) v₀ r' = Mat.zero := by
      intro r' hr'
      rw [hwait_eq r' hr']
      exact hPa r' hr'
    have hb := ih (p₁ ++ [.wait j hj g]) p₂ g hLb hbody hInb
    intro r hr
    have hcat : p₁ ++ UnfoldTree.flatten (.waitExpanded j hj g b) =
        (p₁ ++ [.wait j hj g]) ++ UnfoldTree.flatten b := by
      simp [UnfoldTree.flatten, List.append_assoc]
    rw [hcat, (hb r hr).1, hwait_eq r hr]
    refine ⟨rfl, fun k hk => ?_⟩
    simp only [UnfoldTree.flatten, ClockInstr.waitSites_wait,
      List.singleton_append, List.mem_cons] at hk
    rcases hk with rfl | hkb
    · rw [(hrec r).2.1, hPa r hr]
    · exact (hb r hr).2 k hkb

/-- Shifted Earliest Arrival helper: if `t` is `AllGuardedBy g₀ t`, sits in `L = p₁ ++ flatten t ++ p₂`,
and `P_{g₀} a_in(r) = 0` for all `r < shift`, then any wait `(j, g)` at depth `d` inside `t`
has `P_g a_in(r) = 0` and empty wait slot for `r < shift + (d - 1)`, and `P_g a_out(r) = 0`
for `r < shift + d`. -/
private theorem earliest_arrival_aux (L : List (ClockInstr K J data))
    (hNodup : ClockInstr.DistinctSites L) (v₀ : Vec K data)
    (d : Nat) (j : Fin (J + 1)) (g : Basis data → Bool) (t : UnfoldTree K J data)
    (hSite : UnfoldTree.SiteAtDepth d j g t) :
    ∀ (g₀ : Basis data → Bool) (shift : Nat) (p₁ p₂ : List (ClockInstr K J data)),
      L = p₁ ++ UnfoldTree.flatten t ++ p₂ →
      UnfoldTree.AllGuardedBy g₀ t →
      (∀ r, r < shift → guardProj g₀ ⬝ ClockInstr.aAfter L p₁ v₀ r = Mat.zero) →
      ∃ q₁ hj q₂, UnfoldTree.flatten t = q₁ ++ [.wait j hj g] ++ q₂ ∧
        (∀ r, r < shift + (d - 1) →
          guardProj g ⬝ ClockInstr.aAfter L (p₁ ++ q₁) v₀ r = Mat.zero ∧
          sector (ClockInstr.stateAfter L L v₀ r) j = Mat.zero) ∧
        (∀ r, r < shift + d →
          guardProj g ⬝ ClockInstr.aAfter L (p₁ ++ q₁ ++ [.wait j hj g]) v₀ r = Mat.zero) := by
  induction hSite with
  | @seqL _ _ _ l r hs ih =>
    intro g₀ shift p₁ p₂ hL hGuard hIn
    have hLl : L = p₁ ++ UnfoldTree.flatten l ++ (UnfoldTree.flatten r ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    obtain ⟨q₁, hj, q₂, hflat, h1, h2⟩ := ih g₀ shift p₁ (UnfoldTree.flatten r ++ p₂) hLl hGuard.1 hIn
    refine ⟨q₁, hj, q₂ ++ UnfoldTree.flatten r, ?_, h1, h2⟩
    simp [UnfoldTree.flatten, hflat, List.append_assoc]
  | @seqR _ _ _ l r hs ih =>
    intro g₀ shift p₁ p₂ hL hGuard hIn
    have hLl : L = p₁ ++ UnfoldTree.flatten l ++ (UnfoldTree.flatten r ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hl := offGuard_segment L p₁ (UnfoldTree.flatten r ++ p₂) g₀ l hLl hNodup hGuard.1 v₀ shift hIn
    have hLr : L = (p₁ ++ UnfoldTree.flatten l) ++ UnfoldTree.flatten r ++ p₂ := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hInR : ∀ r', r' < shift →
        guardProj g₀ ⬝ ClockInstr.aAfter L (p₁ ++ UnfoldTree.flatten l) v₀ r' = Mat.zero := by
      intro r' hr'
      rw [(hl r' hr').1]
      exact hIn r' hr'
    obtain ⟨q₁, hj, q₂, hflat, h1, h2⟩ := ih g₀ shift (p₁ ++ UnfoldTree.flatten l) p₂ hLr hGuard.2 hInR
    refine ⟨UnfoldTree.flatten l ++ q₁, hj, q₂, ?_, ?_, ?_⟩
    · simp [UnfoldTree.flatten, hflat, List.append_assoc]
    · simpa [List.append_assoc] using h1
    · simpa [List.append_assoc] using h2
  | @frontier j hj g =>
    intro g₀ shift p₁ p₂ hL hGuard hIn
    have hLw : L = p₁ ++ [.wait j hj g] ++ p₂ := by simpa [UnfoldTree.flatten] using hL
    have hrec := ClockInstr.swapClock_recurrence L p₁ p₂ j hj g hLw hNodup v₀
    have hPa : ∀ r, r < shift →
        guardProj g ⬝ ClockInstr.aAfter L p₁ v₀ r = Mat.zero :=
      fun r hr => guardProj_sub_zero hGuard (hIn r hr)
    refine ⟨[], hj, [], by rfl, ?_, ?_⟩
    · intro r hr
      simp only [Nat.sub_self, Nat.add_zero] at hr
      simp only [List.append_nil]
      exact ⟨hPa r hr, by rw [(hrec r).2.1, hPa r hr]⟩
    · intro r hr
      simp only [List.append_nil]
      cases r with
      | zero =>
        rw [(hrec 0).2.2.1 rfl, ← Mat.mul_assoc, guardProj_mul_guardNotProj, Mat.zero_mul]
      | succ r' =>
        have hr' : r' < shift := by omega
        rw [(hrec (r' + 1)).2.2.2 r' rfl, Mat.mul_add, ← Mat.mul_assoc,
          guardProj_mul_guardNotProj, Mat.zero_mul, Mat.zero_add,
          ← Mat.mul_assoc, guardProj_mul_guardProj, hPa r' hr']
  | @expandedHere j hj g sub =>
    intro g₀ shift p₁ p₂ hL hGuard hIn
    have hLw : L = p₁ ++ [.wait j hj g] ++ (UnfoldTree.flatten sub ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hrec := ClockInstr.swapClock_recurrence L p₁ (UnfoldTree.flatten sub ++ p₂) j hj g hLw hNodup v₀
    have hPa : ∀ r, r < shift →
        guardProj g ⬝ ClockInstr.aAfter L p₁ v₀ r = Mat.zero :=
      fun r hr => guardProj_sub_zero hGuard.1 (hIn r hr)
    refine ⟨[], hj, UnfoldTree.flatten sub, by simp [UnfoldTree.flatten], ?_, ?_⟩
    · intro r hr
      simp only [Nat.sub_self, Nat.add_zero] at hr
      simp only [List.append_nil]
      exact ⟨hPa r hr, by rw [(hrec r).2.1, hPa r hr]⟩
    · intro r hr
      simp only [List.append_nil]
      cases r with
      | zero =>
        rw [(hrec 0).2.2.1 rfl, ← Mat.mul_assoc, guardProj_mul_guardNotProj, Mat.zero_mul]
      | succ r' =>
        have hr' : r' < shift := by omega
        rw [(hrec (r' + 1)).2.2.2 r' rfl, Mat.mul_add, ← Mat.mul_assoc,
          guardProj_mul_guardNotProj, Mat.zero_mul, Mat.zero_add,
          ← Mat.mul_assoc, guardProj_mul_guardProj, hPa r' hr']
  | @inside d j g j0 hj0 g0 sub hs ih =>
    intro g₀ shift p₁ p₂ hL hGuard hIn
    have hLw : L = p₁ ++ [.wait j0 hj0 g0] ++ (UnfoldTree.flatten sub ++ p₂) := by
      simpa [UnfoldTree.flatten, List.append_assoc] using hL
    have hrec0 := ClockInstr.swapClock_recurrence L p₁ (UnfoldTree.flatten sub ++ p₂)
      j0 hj0 g0 hLw hNodup v₀
    have hPa0 : ∀ r, r < shift →
        guardProj g0 ⬝ ClockInstr.aAfter L p₁ v₀ r = Mat.zero :=
      fun r hr => guardProj_sub_zero hGuard.1 (hIn r hr)
    have hAfter0 : ∀ r, r < shift + 1 →
        guardProj g0 ⬝ ClockInstr.aAfter L (p₁ ++ [.wait j0 hj0 g0]) v₀ r = Mat.zero := by
      intro r hr
      cases r with
      | zero =>
        rw [(hrec0 0).2.2.1 rfl, ← Mat.mul_assoc, guardProj_mul_guardNotProj, Mat.zero_mul]
      | succ r' =>
        have hr' : r' < shift := by omega
        rw [(hrec0 (r' + 1)).2.2.2 r' rfl, Mat.mul_add, ← Mat.mul_assoc,
          guardProj_mul_guardNotProj, Mat.zero_mul, Mat.zero_add,
          ← Mat.mul_assoc, guardProj_mul_guardProj, hPa0 r' hr']
    have hLsub : L = (p₁ ++ [.wait j0 hj0 g0]) ++ UnfoldTree.flatten sub ++ p₂ := by
      simpa [List.append_assoc] using hLw
    obtain ⟨q₁, hj, q₂, hflat, h1, h2⟩ := ih g0 (shift + 1) (p₁ ++ [.wait j0 hj0 g0]) p₂
      hLsub hGuard.2 hAfter0
    refine ⟨[.wait j0 hj0 g0] ++ q₁, hj, q₂, ?_, ?_, ?_⟩
    · simp [UnfoldTree.flatten, hflat, List.append_assoc]
    · intro r hr
      have hd1 : d ≥ 1 := hs.pos
      have hr' : r < shift + 1 + (d - 1) := by omega
      simpa [List.append_assoc] using h1 r hr'
    · intro r hr
      have hr' : r < shift + 1 + d := by omega
      simpa [List.append_assoc] using h2 r hr'

/-- **Earliest Arrival Lemma (`docs/operational-semantics.tex` §5.4)**:
For a wait site `(j, g)` at depth `d` inside a `WellGuarded` tree `t` with distinct sites
(`flatten t = p₁ ++ [.wait j hj g] ++ p₂`):
1. Before round `d - 1` (`r < d - 1`), the running input satisfies `P_g a_in(r) = 0` and
   wait slot `j` at the end of round `r` is empty (`= 0`).
2. Before round `d` (`r < d`), the running output right after the wait satisfies `P_g a_out(r) = 0`. -/
theorem earliest_arrival (t : UnfoldTree K J data)
    (hWG : UnfoldTree.WellGuarded t) (hNodup : ClockInstr.DistinctSites (UnfoldTree.flatten t))
    (d : Nat) (j : Fin (J + 1)) (g : Basis data → Bool)
    (hSite : UnfoldTree.SiteAtDepth d j g t) (v₀ : Vec K data) :
    ∃ p₁ hj p₂, UnfoldTree.flatten t = p₁ ++ [.wait j hj g] ++ p₂ ∧
      (∀ r, r < d - 1 →
        guardProj g ⬝ ClockInstr.aAfter (UnfoldTree.flatten t) p₁ v₀ r = Mat.zero ∧
        sector (ClockInstr.stateAfter (UnfoldTree.flatten t)
          (UnfoldTree.flatten t) v₀ r) j = Mat.zero) ∧
      (∀ r, r < d →
        guardProj g ⬝ ClockInstr.aAfter (UnfoldTree.flatten t)
          (p₁ ++ [.wait j hj g]) v₀ r = Mat.zero) := by
  obtain ⟨q₁, hj, q₂, hflat, h1, h2⟩ :=
    earliest_arrival_aux (UnfoldTree.flatten t) hNodup v₀ d j g t hSite (fun _ => true) 0 [] []
      (by simp) (allGuardedBy_true t hWG) (fun r hr => absurd hr (Nat.not_lt_zero _))
  exact ⟨q₁, hj, q₂, hflat, by simpa using h1, by simpa using h2⟩

/-! ### Unfolding expansion & preservation (`docs/operational-semantics.tex` §5.4) -/

/-- Relation witnessing that `t₁` on `(J + ΔJ, data ++ env)` is obtained from `t₀` on `(J, data)`
by replacing every frontier `waitFrontier j hj g` with `waitExpanded j' hj' (liftGuard g) body`,
where `body` is guarded by `liftGuard g` and uses only fresh wait sites `≥ J + 1`. -/
inductive IsExpansion {K : Type} [Lean.Grind.CommRing K] {J : Nat} (ΔJ : Nat)
    {data env : Ports} :
    UnfoldTree K J data → UnfoldTree K (J + ΔJ) (data ++ env) → Prop where
  | leaf (gs : List (Mat K data data)) :
      IsExpansion ΔJ (.leaf gs) (.leaf (gs.map (· ⊗ₖ Mat.id env)))
  | seq {l₀ r₀ l₁ r₁} :
      IsExpansion ΔJ l₀ l₁ → IsExpansion ΔJ r₀ r₁ →
      IsExpansion ΔJ (.seq l₀ r₀) (.seq l₁ r₁)
  | expand {j hj g} (body : UnfoldTree K (J + ΔJ) (data ++ env)) :
      UnfoldTree.AllGuardedBy (liftGuard g) body →
      (∀ k ∈ ClockInstr.waitSites (UnfoldTree.flatten body), J + 1 ≤ k.val) →
      IsExpansion ΔJ (.waitFrontier j hj g)
        (.waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) body)
  | keep {j hj g t₀ t₁} :
      IsExpansion ΔJ t₀ t₁ →
      IsExpansion ΔJ (.waitExpanded j hj g t₀)
        (.waitExpanded (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g) t₁)

private theorem allGuardedBy_lift_leaf {env : Ports} {g : Basis data → Bool}
    {gs : List (Mat K data data)} (hgs : ∀ G ∈ gs, GuardFixed G g) :
    ∀ G ∈ gs.map (· ⊗ₖ Mat.id env), GuardFixed G (liftGuard (env := env) g) := by
  intro G hG
  simp only [List.mem_map] at hG
  obtain ⟨G₀, hG₀, rfl⟩ := hG
  have hfix := hgs G₀ hG₀
  constructor
  · intro d' d hd
    rw [← Basis.append_split d', ← Basis.append_split d]
    simp only [liftGuard] at hd
    simp only [Mat.kron_apply_append, Mat.id_apply, Basis.append_inj]
    rw [hfix.1 _ _ hd]
    by_cases hdd : (Basis.split d').1 = (Basis.split d).1 <;>
      by_cases hee : (Basis.split d').2 = (Basis.split d).2 <;> simp [hdd, hee]
  · intro d' d hd hd'
    rw [← Basis.append_split d', ← Basis.append_split d]
    simp only [liftGuard] at hd hd'
    simp only [Mat.kron_apply_append]
    rw [hfix.2 _ _ hd hd', K_zero_mul]

private theorem allGuardedBy_expansion {env : Ports} (ΔJ : Nat) {t₀ : UnfoldTree K J data}
    {t₁ : UnfoldTree K (J + ΔJ) (data ++ env)} (hExp : IsExpansion ΔJ t₀ t₁) :
    ∀ g, UnfoldTree.AllGuardedBy g t₀ → UnfoldTree.AllGuardedBy (liftGuard g) t₁ := by
  induction hExp with
  | leaf gs =>
    intro g hgs
    exact allGuardedBy_lift_leaf hgs
  | seq _ _ ihl ihr =>
    intro g ⟨hl, hr⟩
    exact ⟨ihl g hl, ihr g hr⟩
  | expand body hbody _ =>
    intro g hle
    exact ⟨fun de hde => hle _ hde, hbody⟩
  | keep hsub ih =>
    intro g ⟨hle, hsubg⟩
    exact ⟨fun de hde => hle _ hde, ih _ hsubg⟩

theorem wellGuarded_expansion {env : Ports} (ΔJ : Nat) {t₀ : UnfoldTree K J data}
    {t₁ : UnfoldTree K (J + ΔJ) (data ++ env)} (hExp : IsExpansion ΔJ t₀ t₁)
    (hWG : UnfoldTree.WellGuarded t₀) : UnfoldTree.WellGuarded t₁ := by
  induction hExp with
  | leaf _ => trivial
  | seq _ _ ihl ihr => exact ⟨ihl hWG.1, ihr hWG.2⟩
  | expand body hbody _ => exact ⟨hbody, allGuardedBy_wellGuarded hbody⟩
  | keep hsub ih => exact ⟨allGuardedBy_expansion ΔJ hsub _ hWG.1, ih hWG.2⟩

/-- Any `AllGuardedBy g body` segment acts as the **identity** on a one-hot state `v`
whose running slot is off `g` (`P_g a = 0`) and whose wait slots for sites in `body` are `0`. -/
theorem applyList_allGuardedBy_id {J' : Nat} {data' : Ports}
    (body : UnfoldTree K J' data') (g : Basis data' → Bool)
    (hG : UnfoldTree.AllGuardedBy g body)
    (v : Vec K (posPorts J' ++ data')) (hv : InOneHot v)
    (hOff : guardProj g ⬝ sector v 0 = Mat.zero)
    (hSites : ∀ k ∈ ClockInstr.waitSites (UnfoldTree.flatten body), sector v k = Mat.zero) :
    ClockInstr.applyList (UnfoldTree.flatten body) v = v := by
  induction body generalizing g with
  | leaf gs =>
    have hleaf : ∀ qs : List (Mat K data' data'),
        (∀ G ∈ qs, GuardFixed G g) → ClockInstr.applyList (qs.map .gate) v = v := by
      intro qs hqs
      induction qs with
      | nil => rfl
      | cons G qs ihqs =>
        have hG_head : GuardFixed G g := hqs G (by simp)
        have hgate : ctrlRun (J := J') G ⬝ v = v := by
          refine eq_of_inOneHot (ctrlRun_preserves_oneHot G hv) hv (fun k => ?_)
          by_cases hk0 : k = 0
          · subst hk0
            rw [sector_ctrlRun_zero]
            exact guardFixed_mul_offGuard G g hG_head _ hOff
          · exact sector_ctrlRun_wait G v hk0
        simp only [List.map_cons, ClockInstr.applyList, ClockInstr.mat]
        rw [hgate]
        exact ihqs (fun H hH => hqs H (by simp [hH]))
    exact hleaf gs hG
  | seq l r ihl ihr =>
    simp only [UnfoldTree.flatten, ClockInstr.applyList_append]
    have hL := ihl g hG.1 hOff (fun k hk => hSites k (by
      simp only [UnfoldTree.flatten, ClockInstr.waitSites_append, List.mem_append]
      exact Or.inl hk))
    rw [hL]
    exact ihr g hG.2 hOff (fun k hk => hSites k (by
      simp only [UnfoldTree.flatten, ClockInstr.waitSites_append, List.mem_append]
      exact Or.inr hk))
  | waitFrontier j hj g' =>
    have hOff' : guardProj g' ⬝ sector v 0 = Mat.zero := guardProj_sub_zero hG hOff
    have hVj : sector v j = Mat.zero := hSites j (by simp [UnfoldTree.flatten])
    simp only [UnfoldTree.flatten, ClockInstr.applyList, ClockInstr.mat]
    refine eq_of_inOneHot (waitGate_preserves_oneHot j g' hv) hv (fun k => ?_)
    by_cases hk0 : k = 0
    · subst hk0
      rw [sector_waitGate_zero hj g', hVj, Mat.mul_zero, Mat.add_zero,
        guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul, hOff']
      ext d; simp [Mat.add_apply, Mat.smul_apply]
    · by_cases hkj : k = j
      · subst hkj
        rw [sector_waitGate_site hj g', hVj, Mat.mul_zero, Mat.add_zero, hOff']
      · exact sector_waitGate_other j g' v hk0 hkj
  | waitExpanded j hj g' sub ih =>
    have hOff' : guardProj g' ⬝ sector v 0 = Mat.zero := guardProj_sub_zero hG.1 hOff
    have hVj : sector v j = Mat.zero := hSites j (by simp [UnfoldTree.flatten])
    have hwait : waitGate (J := J') j g' ⬝ v = v := by
      refine eq_of_inOneHot (waitGate_preserves_oneHot j g' hv) hv (fun k => ?_)
      by_cases hk0 : k = 0
      · subst hk0
        rw [sector_waitGate_zero hj g', hVj, Mat.mul_zero, Mat.add_zero,
          guardNotProj_eq_sub, Mat.add_mul, Mat.id_mul, Mat.smul_mul, hOff']
        ext d; simp [Mat.add_apply, Mat.smul_apply]
      · by_cases hkj : k = j
        · subst hkj
          rw [sector_waitGate_site hj g', hVj, Mat.mul_zero, Mat.add_zero, hOff']
        · exact sector_waitGate_other j g' v hk0 hkj
    simp only [UnfoldTree.flatten, ClockInstr.applyList_append, ClockInstr.applyList, ClockInstr.mat]
    rw [hwait]
    exact ih g' hG.2 hOff' (fun k hk =>
      hSites k (by simp [UnfoldTree.flatten, hk]))

private theorem nodup_wait_prefix_unique {L p₁ p₂ q₁ q₂ : List (ClockInstr K J data)}
    {j : Fin (J + 1)} {hj₁ hj₂ : j ≠ 0} {g₁ g₂ : Basis data → Bool}
    (hNodup : ClockInstr.DistinctSites L)
    (hp : L = p₁ ++ [.wait j hj₁ g₁] ++ p₂)
    (hq : L = q₁ ++ [.wait j hj₂ g₂] ++ q₂) :
    p₁ = q₁ ∧ g₁ = g₂ := by
  induction p₁ generalizing L q₁ with
  | nil =>
    cases q₁ with
    | nil =>
      have h' : [.wait j hj₁ g₁] ++ p₂ = [.wait j hj₂ g₂] ++ q₂ := by
        simpa using hp.symm.trans hq
      injection h' with hw _
      have hg : g₁ = g₂ := (ClockInstr.wait.injEq _ _ _ _ _ _ |>.mp hw).2
      exact ⟨rfl, hg⟩
    | cons x q₁' =>
      exfalso
      have h' : ClockInstr.wait j hj₁ g₁ :: p₂ = x :: (q₁' ++ [.wait j hj₂ g₂] ++ q₂) := by
        simpa [List.append_assoc] using hp.symm.trans hq
      injection h' with hx hrest
      rw [hp] at hNodup
      simp only [List.nil_append, List.singleton_append] at hNodup
      rw [hrest] at hNodup
      simp [ClockInstr.DistinctSites, ClockInstr.waitSites_append, ClockInstr.waitSites_wait] at hNodup
  | cons x p₁' ih =>
    cases q₁ with
    | nil =>
      exfalso
      have h' : ClockInstr.wait j hj₂ g₂ :: q₂ = x :: (p₁' ++ [.wait j hj₁ g₁] ++ p₂) := by
        simpa [List.append_assoc] using hq.symm.trans hp
      injection h' with hx hrest
      rw [hq] at hNodup
      simp only [List.nil_append, List.singleton_append] at hNodup
      rw [hrest] at hNodup
      simp [ClockInstr.DistinctSites, ClockInstr.waitSites_append, ClockInstr.waitSites_wait] at hNodup
    | cons y q₁' =>
      have heq : x :: (p₁' ++ [.wait j hj₁ g₁] ++ p₂) =
          y :: (q₁' ++ [.wait j hj₂ g₂] ++ q₂) := by
        simpa [List.append_assoc] using hp.symm.trans hq
      injection heq with hxy hrest
      subst hxy
      have hNodup' : ClockInstr.DistinctSites (p₁' ++ [.wait j hj₁ g₁] ++ p₂) := by
        rw [hp] at hNodup
        exact ClockInstr.distinctSites_tail hNodup
      have hih := ih hNodup' rfl (by simpa [List.append_assoc] using hrest)
      exact ⟨congrArg (x :: ·) hih.1, hih.2⟩

/-- **Unfolding Preservation Theorem (Extension Lemma, `docs/operational-semantics.tex` §5.4)**:
If `t₀` is `WellGuarded` with all frontier waits at depth `≥ n + 1`, `t₁` is a one-step
expansion `IsExpansion ΔJ t₀ t₁` adding `ΔJ` zero-initialized position bits and `env`
ancillas initialized in `|e₀⟩`, and `flatten t₁` has distinct wait sites,
then for EVERY round `r ≤ n`:
1. `roundEntrance (flatten t₁) (v₀ ⊗ₖ ket e₀) r = embedState ΔJ e₀ (roundEntrance (flatten t₀) v₀ r)`
2. End-of-sweep live states match under `embedState ΔJ e₀`:
   `applyList (flatten t₁) (roundEntrance (flatten t₁) (v₀ ⊗ₖ ket e₀) r) = embedState ΔJ e₀ (applyList (flatten t₀) (roundEntrance (flatten t₀) v₀ r))`
3. Returned active data outputs match modulo `|e₀⟩`:
   `roundReturned (flatten t₁) (v₀ ⊗ₖ ket e₀) r = roundReturned (flatten t₀) v₀ r ⊗ₖ ket e₀`. -/
theorem unfolding_preservation {env : Ports} (ΔJ n : Nat) (e₀ : Basis env)
    (t₀ : UnfoldTree K J data) (t₁ : UnfoldTree K (J + ΔJ) (data ++ env))
    (hExp : IsExpansion ΔJ t₀ t₁)
    (hWG₀ : UnfoldTree.WellGuarded t₀)
    (hMin : UnfoldTree.MinFrontierDepth (n + 1) t₀)
    (hNodup₁ : ClockInstr.DistinctSites (UnfoldTree.flatten t₁))
    (v₀ : Vec K data) :
    ∀ r, r ≤ n →
      ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r =
        embedState ΔJ e₀ (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ r) ∧
      ClockInstr.applyList (UnfoldTree.flatten t₁)
          (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r) =
        embedState ΔJ e₀
          (ClockInstr.applyList (UnfoldTree.flatten t₀)
            (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ r)) ∧
      ClockInstr.roundReturned (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r =
        ClockInstr.roundReturned (UnfoldTree.flatten t₀) v₀ r ⊗ₖ Mat.ket e₀ := by
  have hWG₁ : UnfoldTree.WellGuarded t₁ := wellGuarded_expansion ΔJ hExp hWG₀
  have hStep : ∀ (r : Nat) (_hr : r ≤ n) (s₀ : UnfoldTree K J data)
      (s₁ : UnfoldTree K (J + ΔJ) (data ++ env))
      (_hsExp : IsExpansion ΔJ s₀ s₁)
      (d_enc k : Nat)
      (_hsMin : UnfoldTree.MinFrontierDepth k s₀)
      (_hdk : n + 1 ≤ d_enc + k)
      (_hLift : ∀ d' j' g', UnfoldTree.SiteAtDepth d' j' g' s₁ →
        UnfoldTree.SiteAtDepth (d_enc + d') j' g' t₁)
      (p_pre p_post : List (ClockInstr K (J + ΔJ) (data ++ env)))
      (_hEq : UnfoldTree.flatten t₁ = p_pre ++ UnfoldTree.flatten s₁ ++ p_post)
      (v_in : Vec K (posPorts J ++ data))
      (_hv_oh : InOneHot v_in)
      (_hPre : ClockInstr.applyList p_pre
        (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r) =
          embedState ΔJ e₀ v_in),
      ClockInstr.applyList (UnfoldTree.flatten s₁) (embedState ΔJ e₀ v_in) =
        embedState ΔJ e₀ (ClockInstr.applyList (UnfoldTree.flatten s₀) v_in) := by
    intro r hr s₀ s₁ hsExp
    induction hsExp with
    | leaf gs =>
      intro d_enc k _ _ _ p_pre p_post _ v_in _ _
      have hmap : List.map (ClockInstr.gate (K := K) (J := J + ΔJ) ∘
            fun x : Mat K data data => x ⊗ₖ Mat.id env) gs =
          List.map (liftInstr ΔJ) (gs.map ClockInstr.gate) := by
        simp [Function.comp_def, liftInstr, List.map_map]
      simp only [UnfoldTree.flatten, List.map_map]
      rw [hmap]
      exact applyList_liftInstr_embedState ΔJ e₀ (gs.map ClockInstr.gate) v_in
    | seq hl hr_exp ihl ihr =>
      rename_i l₀ r₀ l₁ r₁
      intro d_enc k hsMin hdk hLift p_pre p_post hEq v_in hv_oh hPre
      have hk_split : UnfoldTree.MinFrontierDepth k l₀ ∧ UnfoldTree.MinFrontierDepth k r₀ := by
        cases k with
        | zero => exact ⟨by simp [UnfoldTree.MinFrontierDepth], by simp [UnfoldTree.MinFrontierDepth]⟩
        | succ m => exact hsMin
      have hEqL : UnfoldTree.flatten t₁ =
          p_pre ++ UnfoldTree.flatten l₁ ++ (UnfoldTree.flatten r₁ ++ p_post) := by
        simpa [UnfoldTree.flatten, List.append_assoc] using hEq
      have hL := ihl d_enc k hk_split.1 hdk
        (fun d' j' g' hs => hLift d' j' g' (.seqL hs))
        p_pre (UnfoldTree.flatten r₁ ++ p_post) hEqL v_in hv_oh hPre
      have hEqR : UnfoldTree.flatten t₁ =
          (p_pre ++ UnfoldTree.flatten l₁) ++ UnfoldTree.flatten r₁ ++ p_post := by
        simpa [UnfoldTree.flatten, List.append_assoc] using hEq
      have hPreR : ClockInstr.applyList (p_pre ++ UnfoldTree.flatten l₁)
          (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r) =
          embedState ΔJ e₀ (ClockInstr.applyList (UnfoldTree.flatten l₀) v_in) := by
        rw [ClockInstr.applyList_append, hPre, hL]
      have hR := ihr d_enc k hk_split.2 hdk
        (fun d' j' g' hs => hLift d' j' g' (.seqR hs))
        (p_pre ++ UnfoldTree.flatten l₁) p_post hEqR
        (ClockInstr.applyList (UnfoldTree.flatten l₀) v_in)
        (ClockInstr.applyList_preserves_oneHot _ hv_oh) hPreR
      simp only [UnfoldTree.flatten, ClockInstr.applyList_append]
      rw [hL, hR]
    | @expand j hj g body hbody hfresh =>
      intro d_enc k hsMin hdk hLift p_pre p_post hEq v_in hv_oh hPre
      have hd_bound : n + 1 ≤ d_enc + 1 := by
        cases k with
        | zero => omega
        | succ m =>
          have hm : m = 0 := hsMin
          subst hm; exact hdk
      have hSite_t₁ : UnfoldTree.SiteAtDepth (d_enc + 1) (castPos ΔJ j) (liftGuard g) t₁ :=
        hLift 1 (castPos ΔJ j) (liftGuard g) UnfoldTree.SiteAtDepth.expandedHere
      obtain ⟨q₁, hj', q₂, hflat_q, _, hpost⟩ :=
        earliest_arrival t₁ hWG₁ hNodup₁ (d_enc + 1) (castPos ΔJ j) (liftGuard g)
          hSite_t₁ (v₀ ⊗ₖ Mat.ket e₀)
      have hEq_w : UnfoldTree.flatten t₁ =
          p_pre ++ [.wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)] ++
            (UnfoldTree.flatten body ++ p_post) := by
        simpa [UnfoldTree.flatten, List.append_assoc] using hEq
      have hq_eq : p_pre = q₁ := (nodup_wait_prefix_unique hNodup₁ hEq_w hflat_q).1
      have hr_lt : r < d_enc + 1 := by omega
      have hOff_post := hpost r hr_lt
      rw [← hq_eq] at hOff_post
      have hv_mid_eq :
          ClockInstr.aAfter (UnfoldTree.flatten t₁)
            (p_pre ++ [.wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)])
            (v₀ ⊗ₖ Mat.ket e₀) r =
          sector (waitGate (J := J + ΔJ) (castPos ΔJ j) (liftGuard g) ⬝
            embedState ΔJ e₀ v_in) 0 := by
        simp only [ClockInstr.aAfter, ClockInstr.stateAfter, ClockInstr.applyList_append,
          ClockInstr.applyList, ClockInstr.mat]
        rw [hPre]
      rw [hv_mid_eq] at hOff_post
      have hv_mid_oh : InOneHot (waitGate (J := J + ΔJ) (castPos ΔJ j) (liftGuard g) ⬝
          embedState ΔJ e₀ v_in) :=
        waitGate_preserves_oneHot _ _ (embedState_inOneHot ΔJ e₀ hv_oh)
      have hSites_zero : ∀ k_site ∈ ClockInstr.waitSites (UnfoldTree.flatten body),
          sector (waitGate (J := J + ΔJ) (castPos ΔJ j) (liftGuard g) ⬝
            embedState ΔJ e₀ v_in) k_site = Mat.zero := by
        intro k_site hk_site
        have hk_ge : J + 1 ≤ k_site.val := hfresh k_site hk_site
        have hk0 : k_site ≠ 0 := fun e => by rw [e] at hk_ge; simp at hk_ge
        have hkj : k_site ≠ castPos ΔJ j := fun e => by
          have := congrArg Fin.val e; simp at this; have := j.isLt; omega
        rw [sector_waitGate_other _ _ _ hk0 hkj, sector_embedState_ge ΔJ e₀ v_in hk_ge]
      have hBody_id := applyList_allGuardedBy_id body (liftGuard g) hbody _ hv_mid_oh
        hOff_post hSites_zero
      simp only [UnfoldTree.flatten, ClockInstr.applyList_append, ClockInstr.applyList,
        ClockInstr.mat]
      rw [hBody_id, waitGate_embedState]
    | @keep j hj g sub₀ sub₁ hsub ih =>
      intro d_enc k hsMin hdk hLift p_pre p_post hEq v_in hv_oh hPre
      have hLift' : ∀ d' j' g', UnfoldTree.SiteAtDepth d' j' g' sub₁ →
          UnfoldTree.SiteAtDepth (d_enc + 1 + d') j' g' t₁ := by
        intro d' j' g' hs
        have h1 := hLift (d' + 1) j' g' (.inside hs)
        rwa [show d_enc + (d' + 1) = d_enc + 1 + d' by omega] at h1
      have hEq' : UnfoldTree.flatten t₁ =
          (p_pre ++ [.wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)]) ++
            UnfoldTree.flatten sub₁ ++ p_post := by
        simpa [UnfoldTree.flatten, List.append_assoc] using hEq
      have hPre' : ClockInstr.applyList
          (p_pre ++ [.wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)])
          (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) r) =
          embedState ΔJ e₀ (waitGate j g ⬝ v_in) := by
        simp only [ClockInstr.applyList_append, ClockInstr.applyList, ClockInstr.mat]
        rw [hPre, waitGate_embedState]
      have hk_sub : ∃ k', UnfoldTree.MinFrontierDepth k' sub₀ ∧ n + 1 ≤ (d_enc + 1) + k' := by
        cases k with
        | zero => exact ⟨0, by simp [UnfoldTree.MinFrontierDepth], by omega⟩
        | succ m => exact ⟨m, hsMin, by omega⟩
      obtain ⟨k', hkMin', hkdk'⟩ := hk_sub
      have hsub_step := ih (d_enc + 1) k' hkMin' hkdk' hLift'
        (p_pre ++ [.wait (castPos ΔJ j) (castPos_ne_zero ΔJ hj) (liftGuard g)]) p_post hEq'
        (waitGate j g ⬝ v_in) (waitGate_preserves_oneHot j g hv_oh) hPre'
      simp only [UnfoldTree.flatten, ClockInstr.applyList_append, ClockInstr.applyList,
        ClockInstr.mat]
      rw [waitGate_embedState, hsub_step]
  intro r hr
  induction r with
  | zero =>
    have hent : ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) 0 =
        embedState ΔJ e₀ (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ 0) :=
      initRun_embedState ΔJ e₀ v₀
    have hlive : ClockInstr.applyList (UnfoldTree.flatten t₁)
          (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) 0) =
        embedState ΔJ e₀
          (ClockInstr.applyList (UnfoldTree.flatten t₀)
            (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ 0)) := by
      rw [hent]
      exact hStep 0 hr t₀ t₁ hExp 0 (n + 1) hMin (by omega)
        (fun d' j' g' hs => by simpa using hs) [] [] (by simp) _
        (ClockInstr.roundEntrance_inOneHot _ _ 0) (by simp [ClockInstr.applyList, hent])
    have hret : ClockInstr.roundReturned (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) 0 =
        ClockInstr.roundReturned (UnfoldTree.flatten t₀) v₀ 0 ⊗ₖ Mat.ket e₀ := by
      simp only [ClockInstr.roundReturned, ClockInstr.aAfter, ClockInstr.stateAfter]
      rw [hlive, sector_embedState_zero]
    exact ⟨hent, hlive, hret⟩
  | succ r' ih =>
    have hr' : r' ≤ n := Nat.le_of_succ_le hr
    have ih' := ih hr'
    have hent : ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) (r' + 1) =
        embedState ΔJ e₀ (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ (r' + 1)) := by
      simp only [ClockInstr.roundEntrance]
      rw [ih'.2.1, projPending_embedState]
    have hlive : ClockInstr.applyList (UnfoldTree.flatten t₁)
          (ClockInstr.roundEntrance (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) (r' + 1)) =
        embedState ΔJ e₀
          (ClockInstr.applyList (UnfoldTree.flatten t₀)
            (ClockInstr.roundEntrance (UnfoldTree.flatten t₀) v₀ (r' + 1))) := by
      rw [hent]
      exact hStep (r' + 1) hr t₀ t₁ hExp 0 (n + 1) hMin (by omega)
        (fun d' j' g' hs => by simpa using hs) [] [] (by simp) _
        (ClockInstr.roundEntrance_inOneHot _ _ (r' + 1)) (by simp [ClockInstr.applyList, hent])
    have hret : ClockInstr.roundReturned (UnfoldTree.flatten t₁) (v₀ ⊗ₖ Mat.ket e₀) (r' + 1) =
        ClockInstr.roundReturned (UnfoldTree.flatten t₀) v₀ (r' + 1) ⊗ₖ Mat.ket e₀ := by
      simp only [ClockInstr.roundReturned, ClockInstr.aAfter, ClockInstr.stateAfter]
      rw [hlive, sector_embedState_zero]
    exact ⟨hent, hlive, hret⟩

end Tree

end While
end Qif
