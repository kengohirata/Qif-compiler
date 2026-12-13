import Qif.OpSem.QuantumClassical
import QifProof.Machine.Circ
import QifProof.While.Adequacy

/-!
# Soundness, progress, and graded adequacy for source-level quantum-classical SOS

Formalizes the small-step reduction `QCStep` over closed runtime configurations
`⟨n, ρ, M⟩` (`Mat K (qs n) (qs n)` and `RTerm`) and proves:

1. **Linear Type & Wire Preservation (`qc_subject_reduction`)**: every step preserves
   closed typing and distinctness/bounds of live heap wires.
2. **Unique Decomposition & Progress (`qc_progress`)**: every well-typed closed
   configuration is a value, takes a unique deterministic/loop step, or is at a
   `meas (wire q)` redex with two outcomes conserving trace (`Tr ρ₀ + Tr ρ₁ = Tr ρ`).
3. **Graded Operational–Denotational Adequacy (`qc_graded_adequacy`)**: the bounded-loop
   operational evaluator `evalQC` agrees with `Graded.returnLe (gConst B₀) (gConst D₀) b`
   and hence with the online SWAP-clock cumulative channel (`returnLe_eq_gradedSum`).
-/

namespace Qif
namespace OpSem

open scoped Mat

/-! ## Heap wire operators on `Mat K (qs n) (qs n)` -/

section HeapOps

/-- Read bit `q` from `Basis (qs n)` (`0` if `q ≥ n`). -/
def qRead : {n : Nat} → Nat → Basis (qs n) → Fin 2
  | 0, _, _ => 0
  | _ + 1, 0, (b, _) => b
  | _ + 1, q + 1, (_, bs) => qRead q bs

/-- Build `Basis (qs n)` from a bit-assignment function `Fin n → Fin 2`. -/
def qBuild : {n : Nat} → (Fin n → Fin 2) → Basis (qs n)
  | 0, _ => ()
  | _ + 1, f => (f 0, qBuild (fun i => f i.succ))

theorem qRead_qBuild : {n : Nat} → (f : Fin n → Fin 2) → (i : Fin n) →
    qRead i.val (qBuild f) = f i
  | 0, _, i => Fin.elim0 i
  | _ + 1, _, ⟨0, _⟩ => rfl
  | _ + 1, f, ⟨k + 1, hk⟩ => qRead_qBuild (fun j => f j.succ) ⟨k, Nat.lt_of_succ_lt_succ hk⟩

theorem qBuild_qRead : {n : Nat} → (x : Basis (qs n)) →
    qBuild (fun i : Fin n => qRead i.val x) = x
  | 0, () => rfl
  | _ + 1, (b, bs) => by
    show (b, qBuild (fun j => qRead j.val bs)) = (b, bs)
    rw [qBuild_qRead bs]

theorem qRead_ext {n : Nat} {x y : Basis (qs n)}
    (h : ∀ i : Fin n, qRead i.val x = qRead i.val y) : x = y := by
  rw [← qBuild_qRead x, ← qBuild_qRead y]
  congr 1
  exact funext h

/-- Orthogonal projector `Π_{q = b}` on `n` heap qubits. -/
def projWire (K : Type) [Lean.Grind.CommRing K] (n q : Nat) (b : Fin 2) :
    Mat K (qs n) (qs n) :=
  Mat.diag (fun x => if qRead q x = b then 1 else 0)

theorem projWire_adj {K : Type} [Scalar K] (n q : Nat) (b : Fin 2) :
    (projWire K n q b)† = projWire K n q b := by
  ext y x
  simp only [Mat.adj_apply, projWire, Mat.diag_apply]
  by_cases hxy : x = y
  · subst hxy
    simp only [ite_true]
    split <;> simp
  · have hyx : y ≠ x := fun e => hxy e.symm
    simp [hxy, hyx, star_zero]

theorem projWire_idem {K : Type} [Scalar K] (n q : Nat) (b : Fin 2) :
    projWire K n q b ⬝ projWire K n q b = projWire K n q b := by
  unfold projWire
  rw [Mat.diag_mul_diag]
  refine Mat.diag_congr fun x => ?_
  split <;> simp

theorem projWire_add {K : Type} [Scalar K] (n q : Nat) :
    projWire K n q 0 + projWire K n q 1 = Mat.id (qs n) := by
  unfold projWire
  rw [Mat.diag_add, ← Mat.diag_one]
  refine Mat.diag_congr fun x => ?_
  rcases fin2_cases (qRead q x) with h | h <;> simp [h]

/-- Measurement branch `Π_{q=b} ρ Π_{q=b}†`. -/
def measBranch (K : Type) [Scalar K] (n q : Nat) (b : Fin 2) (ρ : Mat K (qs n) (qs n)) :
    Mat K (qs n) (qs n) :=
  projWire K n q b ⬝ ρ ⬝ (projWire K n q b)†

/-- Measurement completeness: the two `meas` outcome branches conserve trace. -/
theorem trace_measBranch_sum {K : Type} [Scalar K] (n q : Nat) (ρ : Mat K (qs n) (qs n)) :
    Mat.trace (measBranch K n q 0 ρ) + Mat.trace (measBranch K n q 1 ρ) = Mat.trace ρ := by
  unfold measBranch
  have h0 : Mat.trace (projWire K n q 0 ⬝ ρ ⬝ (projWire K n q 0)†) =
      Mat.trace (((projWire K n q 0)† ⬝ projWire K n q 0) ⬝ ρ) := by
    rw [Mat.trace_mul_comm, ← Mat.mul_assoc]
  have h1 : Mat.trace (projWire K n q 1 ⬝ ρ ⬝ (projWire K n q 1)†) =
      Mat.trace (((projWire K n q 1)† ⬝ projWire K n q 1) ⬝ ρ) := by
    rw [Mat.trace_mul_comm, ← Mat.mul_assoc]
  rw [h0, h1, ← While.trace_add, ← Mat.add_mul, projWire_adj, projWire_adj,
    projWire_idem, projWire_idem, projWire_add, Mat.id_mul]

/-- Basis state projector `|b⟩⟨b|` on one qubit. -/
def ketDensity (K : Type) [Scalar K] (b : Bool) : Mat K [2] [2] :=
  let v : Basis [2] := (if b then 1 else 0, ())
  Mat.ket v ⬝ (Mat.ket v)†

theorem trace_ketDensity {K : Type} [Scalar K] (b : Bool) :
    Mat.trace (ketDensity K b) = 1 := by
  unfold ketDensity
  rw [Mat.trace_mul_comm]
  let v : Basis [2] := (if b then 1 else 0, ())
  have hket : (Mat.ket (K := K) v)† ⬝ Mat.ket v = Mat.id [] := by
    ext ⟨⟩
    simp only [Mat.mul_apply, Mat.adj_apply, Mat.ket_apply, Mat.id_apply, ite_true]
    have hf : ∀ y : Basis [2],
        star (if y = v then (1 : K) else 0) * (if y = v then (1 : K) else 0) =
        if y = v then (1 : K) else 0 := by
      intro y; by_cases hy : y = v <;> simp [hy, star_one', star_zero]
    exact (bsum_congr hf).trans (bsum_ite_eq [2] v (fun _ => (1 : K)))
  rw [hket]
  simp [Mat.trace, Mat.id_apply]

/-- Cast a density matrix along a port equality. -/
def castMat {K : Type} {xs ys : Ports} (h : xs = ys) (ρ : Mat K xs xs) : Mat K ys ys :=
  h ▸ ρ

theorem trace_castMat {K : Type} [Lean.Grind.CommRing K] {xs ys : Ports} (h : xs = ys)
    (ρ : Mat K xs xs) : Mat.trace (castMat h ρ) = Mat.trace ρ := by
  subst h; rfl

/-- Allocate one fresh qubit initialized in `|b⟩⟨b|` at wire index `n`. -/
def allocState (K : Type) [Scalar K] (n : Nat) (b : Bool) (ρ : Mat K (qs n) (qs n)) :
    Mat K (qs (n + 1)) (qs (n + 1)) :=
  castMat (by show qs n ++ qs 1 = qs (n + 1); rw [← qs_add]) (ρ ⊗ₖ ketDensity K b)

theorem trace_allocState {K : Type} [Scalar K] (n : Nat) (b : Bool) (ρ : Mat K (qs n) (qs n)) :
    Mat.trace (allocState K n b ρ) = Mat.trace ρ := by
  unfold allocState
  rw [trace_castMat, Mat.trace_kron, trace_ketDensity, K_mul_one]

/-- Remaining heap wires `[0..n-1] \ ws`. -/
def remWires (n : Nat) (ws : List Nat) : List Nat :=
  (List.range n).filter (fun i => !ws.contains i)

/-- Gather the bits of a list of wire indices into `Basis (qs ws.length)`. -/
def gatherBits {n : Nat} : (ws : List Nat) → Basis (qs n) → Basis (qs ws.length)
  | [], _ => ()
  | q :: qs', x => (qRead q x, gatherBits qs' x)

/-- Look up the bit assigned to wire `i` in `ws` with bits `b`. -/
def lookupWireBit : (ws : List Nat) → Basis (qs ws.length) → Nat → Option (Fin 2)
  | [], _, _ => none
  | q :: qs', (bit, bs), i => if i = q then some bit else lookupWireBit qs' bs i

/-- Permute `Basis (qs n)` into `Basis (qs ws.length ++ qs (remWires n ws).length)`. -/
def wireGatherFn (n : Nat) (ws : List Nat) (x : Basis (qs n)) :
    Basis (qs ws.length ++ qs (remWires n ws).length) :=
  Basis.append (gatherBits ws x) (gatherBits (remWires n ws) x)

/-- Inverse of `wireGatherFn` on valid wire lists. -/
def wireScatterFn (n : Nat) (ws : List Nat)
    (y : Basis (qs ws.length ++ qs (remWires n ws).length)) : Basis (qs n) :=
  let (b₁, b₂) := Basis.split y
  qBuild fun i =>
    match lookupWireBit ws b₁ i.val with
    | some bit => bit
    | none => (lookupWireBit (remWires n ws) b₂ i.val).getD 0

theorem lookupWireBit_gatherBits {n : Nat} {ws : List Nat} (x : Basis (qs n)) (i : Nat) :
    (lookupWireBit ws (gatherBits ws x) i = some (qRead i x) ∧ i ∈ ws) ∨
    (lookupWireBit ws (gatherBits ws x) i = none ∧ i ∉ ws) := by
  induction ws with
  | nil => right; simp [lookupWireBit]
  | cons q qs' ih =>
    simp only [gatherBits, lookupWireBit, List.mem_cons]
    by_cases hiq : i = q
    · subst hiq; left; simp
    · rcases ih with ⟨hl, hm⟩ | ⟨hl, hm⟩
      · left; simp [hiq, hl, hm]
      · right; simp [hiq, hl, hm]

theorem lookupWireBit_gatherBits_mem {n : Nat} {ws : List Nat} (x : Basis (qs n)) {i : Nat}
    (hi : i ∈ ws) : lookupWireBit ws (gatherBits ws x) i = some (qRead i x) := by
  rcases lookupWireBit_gatherBits x i with ⟨hl, _⟩ | ⟨_, hnot⟩
  · exact hl
  · exact absurd hi hnot

theorem lookupWireBit_gatherBits_not_mem {n : Nat} {ws : List Nat} (x : Basis (qs n)) {i : Nat}
    (hi : i ∉ ws) : lookupWireBit ws (gatherBits ws x) i = none := by
  rcases lookupWireBit_gatherBits x i with ⟨_, hmem⟩ | ⟨hl, _⟩
  · exact absurd hmem hi
  · exact hl

theorem wireScatterFn_wireGatherFn (n : Nat) (ws : List Nat) (x : Basis (qs n)) :
    wireScatterFn n ws (wireGatherFn n ws x) = x := by
  apply qRead_ext
  intro i
  simp only [wireScatterFn, wireGatherFn, Basis.split_append, qRead_qBuild]
  by_cases hi : i.val ∈ ws
  · rw [lookupWireBit_gatherBits_mem x hi]
  · rw [lookupWireBit_gatherBits_not_mem x hi]
    have hrem : i.val ∈ remWires n ws := by
      simp [remWires, List.mem_filter, List.mem_range, i.isLt, hi]
    rw [lookupWireBit_gatherBits_mem x hrem]
    rfl

theorem gatherBits_qBuild_of_agree {n : Nat} {ws : List Nat}
    (f : Fin n → Fin 2) (b : Basis (qs ws.length))
    (hws : ∀ q ∈ ws, q < n) (hnod : ws.Nodup)
    (hagree : ∀ i : Fin n, i.val ∈ ws → lookupWireBit ws b i.val = some (f i)) :
    gatherBits ws (qBuild f) = b := by
  induction ws with
  | nil => cases b; rfl
  | cons q qs' ih =>
    cases b with
    | mk bit bs =>
      have hq : q < n := hws q List.mem_cons_self
      have hq_mem : (⟨q, hq⟩ : Fin n).val ∈ q :: qs' := List.mem_cons_self
      have hbit := hagree ⟨q, hq⟩ hq_mem
      simp only [lookupWireBit, ite_true, Option.some.injEq] at hbit
      simp only [gatherBits]
      congr 1
      · rw [qRead_qBuild f ⟨q, hq⟩, hbit]
      · refine ih bs (fun x hx => hws x (List.mem_cons_of_mem _ hx)) (List.nodup_cons.mp hnod).2 ?_
        intro i hi
        have hne : i.val ≠ q := fun e => (List.nodup_cons.mp hnod).1 (e ▸ hi)
        have h := hagree i (List.mem_cons_of_mem _ hi)
        simpa [lookupWireBit, hne] using h

theorem remWires_nodup (n : Nat) (ws : List Nat) : (remWires n ws).Nodup :=
  (List.nodup_range).filter _

theorem remWires_lt (n : Nat) (ws : List Nat) : ∀ q ∈ remWires n ws, q < n := by
  intro q hq
  simp [remWires, List.mem_filter, List.mem_range] at hq
  exact hq.1

private theorem lookupWireBit_mem : ∀ (ls : List Nat) (bs : Basis (qs ls.length)) {i : Nat},
    i ∈ ls → ∃ bit, lookupWireBit ls bs i = some bit
  | [], _, _, hmem => by simp at hmem
  | q :: qs', (bit, bs'), i, hmem => by
    simp only [lookupWireBit]
    by_cases h : i = q
    · exact ⟨bit, by simp [h]⟩
    · obtain ⟨b', hb'⟩ := lookupWireBit_mem qs' bs' ((List.mem_cons.mp hmem).resolve_left h)
      exact ⟨b', by simp [h, hb']⟩

private theorem lookupWireBit_not_mem : ∀ (ls : List Nat) (bs : Basis (qs ls.length)) {i : Nat},
    i ∉ ls → lookupWireBit ls bs i = none
  | [], _, _, _ => rfl
  | q :: qs', (_, bs'), i, hnot => by
    have hne : i ≠ q := fun e => hnot (e ▸ List.mem_cons_self)
    simp only [lookupWireBit, hne, ite_false]
    exact lookupWireBit_not_mem qs' bs' (fun h => hnot (List.mem_cons_of_mem _ h))

theorem wireGatherFn_wireScatterFn (n : Nat) (ws : List Nat) (hvw : ValidWires n ws)
    (y : Basis (qs ws.length ++ qs (remWires n ws).length)) :
    wireGatherFn n ws (wireScatterFn n ws y) = y := by
  rcases hvw with ⟨hnod, hlt⟩
  rw [← Basis.append_split y]
  simp only [wireGatherFn, wireScatterFn, Basis.split_append]
  congr 1
  · refine gatherBits_qBuild_of_agree _ _ hlt hnod ?_
    intro i hi
    obtain ⟨bit, hbit⟩ := lookupWireBit_mem ws (Basis.split y).1 hi
    rw [hbit]
  · refine gatherBits_qBuild_of_agree _ _ (remWires_lt n ws) (remWires_nodup n ws) ?_
    intro i hi
    have hnotin : i.val ∉ ws := by
      simp only [remWires, List.mem_filter, Bool.not_eq_true'] at hi
      simpa using hi.2
    rw [lookupWireBit_not_mem ws (Basis.split y).1 hnotin]
    obtain ⟨bit, hbit⟩ := lookupWireBit_mem (remWires n ws) (Basis.split y).2 hi
    simp [hbit]

/-- Permutation matrix moving `ws` to the front of `qs n`. -/
def wirePermMat (K : Type) [Lean.Grind.CommRing K] (n : Nat) (ws : List Nat) :
    Mat K (qs n) (qs ws.length ++ qs (remWires n ws).length) :=
  Mat.ofFun (wireGatherFn n ws)

theorem wirePermMat_unitary {K : Type} [Scalar K] (n : Nat) (ws : List Nat) (hvw : ValidWires n ws) :
    (wirePermMat K n ws).Unitary :=
  Mat.Unitary.ofFun (wireGatherFn n ws) (wireScatterFn n ws)
    (wireScatterFn_wireGatherFn n ws) (wireGatherFn_wireScatterFn n ws hvw)

/-- Place a `ws.length`-qubit matrix `U` onto the distinct wires `ws` of an `n`-qubit heap. -/
def liftOnWires {K : Type} [Scalar K] (n : Nat) (ws : List Nat)
    (U : Mat K (qs ws.length) (qs ws.length)) : Mat K (qs n) (qs n) :=
  let P := wirePermMat K n ws
  P† ⬝ (U ⊗ₖ Mat.id (qs (remWires n ws).length)) ⬝ P

theorem liftOnWires_unitary {K : Type} [Scalar K] (n : Nat) (ws : List Nat)
    (hvw : ValidWires n ws) {U : Mat K (qs ws.length) (qs ws.length)} (hU : U.Unitary) :
    (liftOnWires n ws U).Unitary := by
  have hP := wirePermMat_unitary (K := K) n ws hvw
  exact ((hP.adj.mul (hU.kron Mat.Unitary.id)).mul hP)

/-- Extract the reduced density matrix on the ordered wires `ws` by tracing out all
remaining heap wires. -/
def extractWires {K : Type} [Scalar K] (n : Nat) (ws : List Nat) (ρ : Mat K (qs n) (qs n)) :
    Mat K (qs ws.length) (qs ws.length) :=
  let P := wirePermMat K n ws
  Mat.ptraceR (qs ws.length) (qs (remWires n ws).length) (P ⬝ ρ ⬝ P†)

theorem trace_extractWires {K : Type} [Scalar K] (n : Nat) (ws : List Nat)
    (hvw : ValidWires n ws) (ρ : Mat K (qs n) (qs n)) :
    Mat.trace (extractWires n ws ρ) = Mat.trace ρ := by
  unfold extractWires
  rw [Mat.trace_ptraceR]
  have hP := wirePermMat_unitary (K := K) n ws hvw
  rw [Mat.trace_mul_comm, ← Mat.mul_assoc, hP.1, Mat.id_mul]

end HeapOps

/-! ## Operational semantics `QCConfig` and `QCStep` -/

/-- Closed runtime configuration `⟨ρ, M⟩` over an `n`-qubit heap. -/
structure QCConfig (K : Type) where
  n : Nat
  state : Mat K (qs n) (qs n)
  term : RTerm

/-- Small-step reduction relation for closed C-mode quantum-classical configurations. -/
inductive QCStep (K : Type) [Scalar K] [GateInterp K] :
    QCLabel → QCConfig K → QCConfig K → Prop where
  | beta {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (A : Ty) (M V : RTerm)
      (hV : IsVal V) :
      QCStep K .det ⟨n, ρ, E.plug (.app (.lam A M) V)⟩ ⟨n, ρ, E.plug (M.subst0 V)⟩
  | letUnit {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (N : RTerm) :
      QCStep K .det ⟨n, ρ, E.plug (.letUnit .unit N)⟩ ⟨n, ρ, E.plug N⟩
  | letPair {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (V₁ V₂ N : RTerm)
      (h₁ : IsVal V₁) (h₂ : IsVal V₂) :
      QCStep K .det ⟨n, ρ, E.plug (.letPair (.pair V₁ V₂) N)⟩
        ⟨n, ρ, E.plug (N.substPair V₁ V₂)⟩
  | ifTrue {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (M₁ M₂ : RTerm) :
      QCStep K .det ⟨n, ρ, E.plug (.cif (.bconst true) M₁ M₂)⟩ ⟨n, ρ, E.plug M₁⟩
  | ifFalse {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (M₁ M₂ : RTerm) :
      QCStep K .det ⟨n, ρ, E.plug (.cif (.bconst false) M₁ M₂)⟩ ⟨n, ρ, E.plug M₂⟩
  | whileUnfold {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (X : Ty) (S V : RTerm)
      (hV : IsVal V) :
      QCStep K .loop ⟨n, ρ, E.plug (.app (.whileVal X S) V)⟩
        ⟨n, ρ, E.plug (.letPair (S.subst0 V) (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1)))⟩
  | allocKet {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (b : Bool) :
      QCStep K .det ⟨n, ρ, E.plug (.ket b)⟩
        ⟨n + 1, allocState K n b ρ, E.plug (.wire n)⟩
  | applyUnitary {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (k : Nat) (c : Circ k)
      (V : RTerm) (ws : List Nat) (hws : wireList? V = some ws) (hlen : ws.length = k)
      (hvw : ValidWires n ws) :
      QCStep K .det ⟨n, ρ, E.plug (.app (.gateVal k c) V)⟩
        ⟨n, liftOnWires n ws (hlen ▸ (Circ.toCircuit c).denote) ⬝ ρ ⬝
              (liftOnWires n ws (hlen ▸ (Circ.toCircuit c).denote))†,
          E.plug V⟩
  | meas {n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (q : Nat) (hq : q < n) (b : Bool) :
      QCStep K (.meas b) ⟨n, ρ, E.plug (.meas (.wire q))⟩
        ⟨n, measBranch K n q (if b then 1 else 0) ρ, E.plug (.bconst b)⟩

/-- Well-formedness of a closed configuration against linear wire list `Δ` and result type `A`. -/
def QCConfig.WF {K : Type} (cfg : QCConfig K) (Δ : List Nat) (A : Ty) : Prop :=
  ValidWires cfg.n Δ ∧ HasType cfg.n [] Δ cfg.term A

/-! ## Type and linear wire preservation (`qc_subject_reduction`) -/

section SubjectReduction

theorem allNone_append {Γ₁ Γ₂ : List (Option Ty)} :
    AllNone (Γ₁ ++ Γ₂) ↔ AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction Γ₁ with
  | nil => simp [AllNone]
  | cons x Γ₁ ih =>
    cases x with
    | none => simp [AllNone, ih]
    | some _ => simp [AllNone]

theorem singleVarCtx_at_some {A B : Ty} {P Γ₀ : List (Option Ty)} {k : Nat}
    (hs : singleVarCtx A (P ++ some B :: Γ₀) k) :
    B = A ∧ k = P.length ∧ AllNone P ∧ AllNone Γ₀ := by
  induction P generalizing k with
  | nil =>
    cases k with
    | zero => exact ⟨hs.1, rfl, trivial, hs.2⟩
    | succ k => exact False.elim hs
  | cons x P ih =>
    cases x with
    | none =>
      cases k with
      | zero => exact False.elim hs
      | succ k =>
        obtain ⟨rfl, rfl, hP, hΓ₀⟩ := ih hs
        exact ⟨rfl, rfl, hP, hΓ₀⟩
    | some _ =>
      cases k with
      | zero =>
        simp only [List.cons_append, singleVarCtx, allNone_append] at hs
        exact False.elim hs.2.2
      | succ k => exact False.elim hs

theorem splitOpt_append_none : ∀ {P Γ₀ Γ₁₀ Γ₂₀ : List (Option Ty)},
    SplitOpt (P ++ none :: Γ₀) Γ₁₀ Γ₂₀ →
    ∃ P₁ P₂ Γ₁ Γ₂, Γ₁₀ = P₁ ++ none :: Γ₁ ∧ Γ₂₀ = P₂ ++ none :: Γ₂ ∧
      SplitOpt P P₁ P₂ ∧ SplitOpt Γ₀ Γ₁ Γ₂
  | [], _, _, _, hs => by
    cases hs with
    | none h => exact ⟨[], [], _, _, rfl, rfl, .nil, h⟩
  | _ :: P, Γ₀, _, _, hs => by
    cases hs with
    | none h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, rfl, rfl, hP, hΓ⟩ := splitOpt_append_none h
      exact ⟨none :: P₁, none :: P₂, Γ₁, Γ₂, rfl, rfl, .none hP, hΓ⟩
    | left h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, rfl, rfl, hP, hΓ⟩ := splitOpt_append_none h
      exact ⟨some _ :: P₁, none :: P₂, Γ₁, Γ₂, rfl, rfl, .left hP, hΓ⟩
    | right h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, rfl, rfl, hP, hΓ⟩ := splitOpt_append_none h
      exact ⟨none :: P₁, some _ :: P₂, Γ₁, Γ₂, rfl, rfl, .right hP, hΓ⟩

theorem splitOpt_append_some : ∀ {B : Ty} {P Γ₀ Γ₁₀ Γ₂₀ : List (Option Ty)},
    SplitOpt (P ++ some B :: Γ₀) Γ₁₀ Γ₂₀ →
    ∃ P₁ P₂ Γ₁ Γ₂, SplitOpt P P₁ P₂ ∧ SplitOpt Γ₀ Γ₁ Γ₂ ∧
      ((Γ₁₀ = P₁ ++ some B :: Γ₁ ∧ Γ₂₀ = P₂ ++ none :: Γ₂) ∨
       (Γ₁₀ = P₁ ++ none :: Γ₁ ∧ Γ₂₀ = P₂ ++ some B :: Γ₂))
  | _, [], _, _, _, hs => by
    cases hs with
    | left h => exact ⟨[], [], _, _, .nil, h, Or.inl ⟨rfl, rfl⟩⟩
    | right h => exact ⟨[], [], _, _, .nil, h, Or.inr ⟨rfl, rfl⟩⟩
  | _, _ :: _, _, _, _, hs => by
    cases hs with
    | none h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some h
      rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨none :: P₁, none :: P₂, Γ₁, Γ₂, .none hP, hΓ, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨none :: P₁, none :: P₂, Γ₁, Γ₂, .none hP, hΓ, Or.inr ⟨rfl, rfl⟩⟩
    | left h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some h
      rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨some _ :: P₁, none :: P₂, Γ₁, Γ₂, .left hP, hΓ, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨some _ :: P₁, none :: P₂, Γ₁, Γ₂, .left hP, hΓ, Or.inr ⟨rfl, rfl⟩⟩
    | right h =>
      obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some h
      rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨none :: P₁, some _ :: P₂, Γ₁, Γ₂, .right hP, hΓ, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨none :: P₁, some _ :: P₂, Γ₁, Γ₂, .right hP, hΓ, Or.inr ⟨rfl, rfl⟩⟩

theorem splitOpt_append_mk {P P₁ P₂ Γ₀ Γ₁ Γ₂ : List (Option Ty)}
    (hP : SplitOpt P P₁ P₂) (hΓ : SplitOpt Γ₀ Γ₁ Γ₂) :
    SplitOpt (P ++ Γ₀) (P₁ ++ Γ₁) (P₂ ++ Γ₂) := by
  induction hP with
  | nil => exact hΓ
  | none _ ih => exact .none ih
  | left _ ih => exact .left ih
  | right _ ih => exact .right ih

theorem splitOpt_length {Γ Γ₁ Γ₂ : List (Option Ty)} (h : SplitOpt Γ Γ₁ Γ₂) :
    Γ₁.length = Γ.length ∧ Γ₂.length = Γ.length := by
  induction h with
  | nil => exact ⟨rfl, rfl⟩
  | none _ ih | left _ ih | right _ ih => exact ⟨congrArg Nat.succ ih.1, congrArg Nat.succ ih.2⟩

theorem singleVarCtx_lt {A : Ty} : ∀ {Γ : List (Option Ty)} {k : Nat},
    singleVarCtx A Γ k → k < Γ.length
  | none :: _, _ + 1, h => Nat.succ_lt_succ (singleVarCtx_lt h)
  | some _ :: _, 0, _ => Nat.zero_lt_succ _

theorem HasType.shift_eq_self {n : Nat} : ∀ {Γ Δ M A},
    HasType n Γ Δ M A → ∀ c, Γ.length ≤ c → M.shift c = M := by
  intro Γ Δ M A ht
  induction ht with
  | var hs =>
    intro c hle
    have hlt := Nat.lt_of_lt_of_le (singleVarCtx_lt hs) hle
    simp [RTerm.shift, hlt]
  | wire | unit | bconst | ket | gateVal => intro c _; rfl
  | pair hs _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | lam _ ih =>
    intro c hle
    simp [RTerm.shift, ih (c + 1) (Nat.succ_le_succ hle)]
  | app hs _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | letUnit hs _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | letPair hs _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    have h1 := ih₁ c (hl₁ ▸ hle)
    have h2 := ih₂ (c + 2) (by simp only [List.length_cons] at *; omega)
    simp only [RTerm.shift, h1, h2]
  | cif hs _ _ _ _ ihc ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.shift, ihc c (hl₁ ▸ hle), ih₁ c (hl₂ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | meas _ ih =>
    intro c hle
    simp [RTerm.shift, ih c hle]
  | whileVal _ _ _ ihS =>
    intro c _
    simp [RTerm.shift, ihS (c + 1) (Nat.succ_le_succ (Nat.zero_le _))]
  | wirePerm _ _ ih =>
    intro c hle
    exact ih c hle

theorem HasType.subst_eq_self {n : Nat} : ∀ {Γ Δ M A},
    HasType n Γ Δ M A → ∀ k V, Γ.length ≤ k → M.subst k V = M := by
  intro Γ Δ M A ht
  induction ht with
  | var hs =>
    intro k V hle
    have hlt := Nat.lt_of_lt_of_le (singleVarCtx_lt hs) hle
    have hne : _ ≠ k := Nat.ne_of_lt hlt
    simp [RTerm.subst, hne, hlt]
  | wire | unit | bconst | ket | gateVal => intro k V _; rfl
  | pair hs _ _ _ ih₁ ih₂ =>
    intro k V hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.subst, ih₁ k V (hl₁ ▸ hle), ih₂ k V (hl₂ ▸ hle)]
  | lam _ ih =>
    intro k V hle
    simp [RTerm.subst, ih (k + 1) (V.shift 0) (Nat.succ_le_succ hle)]
  | app hs _ _ _ ih₁ ih₂ =>
    intro k V hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.subst, ih₁ k V (hl₁ ▸ hle), ih₂ k V (hl₂ ▸ hle)]
  | letUnit hs _ _ _ ih₁ ih₂ =>
    intro k V hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.subst, ih₁ k V (hl₁ ▸ hle), ih₂ k V (hl₂ ▸ hle)]
  | letPair hs _ _ _ ih₁ ih₂ =>
    intro k V hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    have h1 := ih₁ k V (hl₁ ▸ hle)
    have h2 := ih₂ (k + 2) ((V.shift 0).shift 0) (by simp only [List.length_cons] at *; omega)
    simp only [RTerm.subst, h1, h2]
  | cif hs _ _ _ _ ihc ih₁ ih₂ =>
    intro k V hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [RTerm.subst, ihc k V (hl₁ ▸ hle), ih₁ k V (hl₂ ▸ hle), ih₂ k V (hl₂ ▸ hle)]
  | meas _ ih =>
    intro k V hle
    simp [RTerm.subst, ih k V hle]
  | whileVal _ _ _ ihS =>
    intro k V _
    simp [RTerm.subst, ihS (k + 1) (V.shift 0) (Nat.succ_le_succ (Nat.zero_le _))]
  | wirePerm _ _ ih =>
    intro k V hle
    exact ih k V hle

theorem splitOpt_allNone : ∀ {Γ : List (Option Ty)}, AllNone Γ → SplitOpt Γ Γ Γ
  | [], _ => .nil
  | none :: _, h => .none (splitOpt_allNone h)

theorem singleVarCtx_weaken_right {A : Ty} {P : List (Option Ty)} (hP : AllNone P)
    (Γ : List (Option Ty)) (k : Nat) (h : singleVarCtx A Γ k) :
    singleVarCtx A (Γ ++ P) k := by
  induction Γ generalizing k with
  | nil => cases k <;> exact False.elim h
  | cons x Γ ih =>
    cases x with
    | none =>
      cases k with
      | zero => exact False.elim h
      | succ k => exact ih k h
    | some _ =>
      cases k with
      | zero => exact ⟨h.1, allNone_append.mpr ⟨h.2, hP⟩⟩
      | succ k => exact False.elim h

theorem HasType.weaken_allNone {n : Nat} {P : List (Option Ty)} (hP : AllNone P) :
    ∀ {Γ Δ M A}, HasType n Γ Δ M A → HasType n (Γ ++ P) Δ M A := by
  intro Γ Δ M A ht
  induction ht with
  | var hs => exact .var (singleVarCtx_weaken_right hP _ _ hs)
  | wire hΓ hq => exact .wire (allNone_append.mpr ⟨hΓ, hP⟩) hq
  | unit hΓ => exact .unit (allNone_append.mpr ⟨hΓ, hP⟩)
  | bconst hΓ => exact .bconst (allNone_append.mpr ⟨hΓ, hP⟩)
  | ket hΓ => exact .ket (allNone_append.mpr ⟨hΓ, hP⟩)
  | pair hs hws _ _ ih₁ ih₂ =>
    exact .pair (splitOpt_append_mk hs (splitOpt_allNone hP)) hws ih₁ ih₂
  | lam _ ih => exact .lam ih
  | app hs hws _ _ ih₁ ih₂ =>
    exact .app (splitOpt_append_mk hs (splitOpt_allNone hP)) hws ih₁ ih₂
  | letUnit hs hws _ _ ih₁ ih₂ =>
    exact .letUnit (splitOpt_append_mk hs (splitOpt_allNone hP)) hws ih₁ ih₂
  | letPair hs hws _ _ ih₁ ih₂ =>
    exact .letPair (splitOpt_append_mk hs (splitOpt_allNone hP)) hws ih₁ ih₂
  | cif hs hws _ _ _ ihc ih₁ ih₂ =>
    exact .cif (splitOpt_append_mk hs (splitOpt_allNone hP)) hws ihc ih₁ ih₂
  | meas _ ih => exact .meas ih
  | whileVal hΓ hfo hS => exact .whileVal (allNone_append.mpr ⟨hΓ, hP⟩) hfo hS
  | gateVal c hΓ => exact .gateVal c (allNone_append.mpr ⟨hΓ, hP⟩)
  | wirePerm hp _ ih => exact .wirePerm hp ih

theorem HasType.of_nil {n : Nat} {Δ : List Nat} {M : RTerm} {A : Ty}
    (ht : HasType n [] Δ M A) {Γ : List (Option Ty)} (hΓ : AllNone Γ) :
    HasType n Γ Δ M A := by
  simpa using ht.weaken_allNone hΓ

theorem HasType.weakenHeap {n n' : Nat} (hle : n ≤ n') :
    ∀ {Γ Δ M A}, HasType n Γ Δ M A → HasType n' Γ Δ M A := by
  intro Γ Δ M A ht
  induction ht with
  | var hs => exact .var hs
  | wire hΓ hq => exact .wire hΓ (Nat.lt_of_lt_of_le hq hle)
  | unit hΓ => exact .unit hΓ
  | bconst hΓ => exact .bconst hΓ
  | ket hΓ => exact .ket hΓ
  | pair hs hws _ _ ih₁ ih₂ => exact .pair hs hws ih₁ ih₂
  | lam _ ih => exact .lam ih
  | app hs hws _ _ ih₁ ih₂ => exact .app hs hws ih₁ ih₂
  | letUnit hs hws _ _ ih₁ ih₂ => exact .letUnit hs hws ih₁ ih₂
  | letPair hs hws _ _ ih₁ ih₂ => exact .letPair hs hws ih₁ ih₂
  | cif hs hws _ _ _ ihc ih₁ ih₂ => exact .cif hs hws ihc ih₁ ih₂
  | meas _ ih => exact .meas ih
  | whileVal hΓ hfo _ ihS => exact .whileVal hΓ hfo ihS
  | gateVal c hΓ => exact .gateVal c hΓ
  | wirePerm hp _ ih => exact .wirePerm hp ih

theorem wireSplit_perm_append : ∀ {Δ Δ₁ Δ₂ : List Nat},
    WireSplit Δ Δ₁ Δ₂ → List.Perm (Δ₁ ++ Δ₂) Δ
  | _, _, _, .nil => .refl _
  | _, _, _, .left h => .cons _ (wireSplit_perm_append h)
  | _, _, _, .right h => (List.perm_middle).trans (.cons _ (wireSplit_perm_append h))

theorem singleVarCtx_drop_none {A : Ty} {P Γ₀ : List (Option Ty)} {k : Nat}
    (hs : singleVarCtx A (P ++ none :: Γ₀) k) :
    k ≠ P.length ∧ singleVarCtx A (P ++ Γ₀) (if k < P.length then k else k - 1) := by
  induction P generalizing k with
  | nil =>
    cases k with
    | zero => exact False.elim hs
    | succ k => exact ⟨Nat.succ_ne_zero k, hs⟩
  | cons x P ih =>
    cases x with
    | none =>
      cases k with
      | zero => exact False.elim hs
      | succ k =>
        obtain ⟨hne, hs'⟩ := ih hs
        refine ⟨by simp [hne], ?_⟩
        by_cases hlt : k < P.length
        · have h1 : k + 1 < (none :: P).length := Nat.succ_lt_succ hlt
          simp only [h1, ite_true]
          change singleVarCtx A (P ++ Γ₀) k
          simpa [hlt] using hs'
        · have h1 : ¬ k + 1 < (none :: P).length := by simp [hlt]
          simp only [hlt, ite_false] at hs'
          simp only [h1, ite_false, Nat.add_sub_cancel]
          cases k with
          | zero => omega
          | succ k' => exact hs'
    | some C =>
      cases k with
      | zero =>
        simp only [List.cons_append, singleVarCtx, allNone_append] at hs
        exact ⟨by simp, ⟨hs.1, allNone_append.mpr ⟨hs.2.1, hs.2.2⟩⟩⟩
      | succ k => exact False.elim hs

/-- Substituting at a `none` slot drops the slot without introducing `V`. -/
theorem HasType.subst_none {n : Nat} (V : RTerm) :
    ∀ {Γ Δ M A}, HasType n Γ Δ M A →
      ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ none :: Γ₀ →
        HasType n (P ++ Γ₀) Δ (M.subst P.length V) A := by
  intro Γ Δ M A ht
  induction ht generalizing V with
  | var hs =>
    intro P Γ₀ e; subst e
    obtain ⟨hne, hs'⟩ := singleVarCtx_drop_none hs
    simp only [RTerm.subst, hne, ite_false]
    split <;> exact .var (by simpa [*] using hs')
  | wire hΓ hq =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .wire (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩) hq
  | unit hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .unit (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | bconst hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .bconst (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | ket hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .ket (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | pair hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .pair (splitOpt_append_mk hP hΓ) hws (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | lam _ ih =>
    intro P Γ₀ e; subst e
    exact .lam (ih (V.shift 0) (P := _ :: P) rfl)
  | app hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .app (splitOpt_append_mk hP hΓ) hws (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | letUnit hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .letUnit (splitOpt_append_mk hP hΓ) hws (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | letPair hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .letPair (splitOpt_append_mk hP hΓ) hws (hlen₁ ▸ ih₁ V e₁)
      (by simpa [hlen₂] using ih₂ ((V.shift 0).shift 0) (P := _ :: _ :: P₂) (by simp [e₂]))
  | cif hs hws _ _ _ ihc ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .cif (splitOpt_append_mk hP hΓ) hws (hlen₁ ▸ ihc V e₁)
      (hlen₂ ▸ ih₁ V e₂) (hlen₂ ▸ ih₂ V e₂)
  | meas _ ih =>
    intro P Γ₀ e; exact .meas (ih V e)
  | whileVal hΓ hfo hS =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    simp only [RTerm.subst]
    rw [hS.subst_eq_self (P.length + 1) (V.shift 0) (by simp)]
    exact .whileVal (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩) hfo hS
  | gateVal c hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .gateVal c (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | wirePerm hp _ ih =>
    intro P Γ₀ e; exact .wirePerm hp (ih V e)

theorem wireSplit_append_left : ∀ {Δ Δ₁ Δ₂ : List Nat} (Δ₃ : List Nat),
    WireSplit Δ Δ₁ Δ₂ → WireSplit (Δ ++ Δ₃) (Δ₁ ++ Δ₃) Δ₂
  | _, _, _, Δ₃, .nil => by
    induction Δ₃ with
    | nil => exact .nil
    | cons q Δ₃ ih => exact .left ih
  | _, _, _, Δ₃, .left h => .left (wireSplit_append_left Δ₃ h)
  | _, _, _, Δ₃, .right h => .right (wireSplit_append_left Δ₃ h)

theorem wireSplit_append_right : ∀ {Δ Δ₁ Δ₂ : List Nat} (Δ₃ : List Nat),
    WireSplit Δ Δ₁ Δ₂ → WireSplit (Δ ++ Δ₃) Δ₁ (Δ₂ ++ Δ₃)
  | _, _, _, Δ₃, .nil => by
    induction Δ₃ with
    | nil => exact .nil
    | cons q Δ₃ ih => exact .right ih
  | _, _, _, Δ₃, .left h => .left (wireSplit_append_right Δ₃ h)
  | _, _, _, Δ₃, .right h => .right (wireSplit_append_right Δ₃ h)

/-- Closed-value linear substitution theorem. -/
theorem HasType.subst_closed {n : Nat} {Δ_V : List Nat} {V : RTerm} {B : Ty}
    (hV : HasType n [] Δ_V V B) :
    ∀ {Γ Δ₁ M A}, HasType n Γ Δ₁ M A →
      ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ some B :: Γ₀ →
        HasType n (P ++ Γ₀) (Δ₁ ++ Δ_V) (M.subst P.length V) A := by
  have hshift : V.shift 0 = V := hV.shift_eq_self 0 (Nat.le_refl 0)
  intro Γ Δ₁ M A ht
  induction ht with
  | var hs =>
    intro P Γ₀ e; subst e
    obtain ⟨rfl, hk, hP, hΓ₀⟩ := singleVarCtx_at_some hs
    simp only [RTerm.subst, hk, ite_true, List.nil_append]
    exact hV.of_nil (allNone_append.mpr ⟨hP, hΓ₀⟩)
  | wire hΓ _ =>
    intro P Γ₀ e; subst e
    exfalso; rw [allNone_append] at hΓ; exact hΓ.2
  | unit hΓ | bconst hΓ | ket hΓ | whileVal hΓ _ _ | gateVal _ hΓ =>
    intro P Γ₀ e; subst e
    exfalso; rw [allNone_append] at hΓ; exact hΓ.2
  | pair hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact .pair (splitOpt_append_mk hP hΓ) (wireSplit_append_left Δ_V hws)
        (hlen₁ ▸ ih₁ e₁) (hlen₂ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₂)
    · exact .pair (splitOpt_append_mk hP hΓ) (wireSplit_append_right Δ_V hws)
        (hlen₁ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₁) (hlen₂ ▸ ih₂ e₂)
  | lam _ ih =>
    intro P Γ₀ e; subst e
    exact .lam (by simpa [RTerm.subst, hshift] using ih (P := _ :: P) rfl)
  | app hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact .app (splitOpt_append_mk hP hΓ) (wireSplit_append_left Δ_V hws)
        (hlen₁ ▸ ih₁ e₁) (hlen₂ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₂)
    · exact .app (splitOpt_append_mk hP hΓ) (wireSplit_append_right Δ_V hws)
        (hlen₁ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₁) (hlen₂ ▸ ih₂ e₂)
  | letUnit hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact .letUnit (splitOpt_append_mk hP hΓ) (wireSplit_append_left Δ_V hws)
        (hlen₁ ▸ ih₁ e₁) (hlen₂ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₂)
    · exact .letUnit (splitOpt_append_mk hP hΓ) (wireSplit_append_right Δ_V hws)
        (hlen₁ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₁) (hlen₂ ▸ ih₂ e₂)
  | @letPair _ _ _ _ _ _ _ _ A₁ B₁ _ hs hws _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂', hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact .letPair (splitOpt_append_mk hP hΓ) (wireSplit_append_left Δ_V hws)
        (hlen₁ ▸ ih₁ e₁)
        (by simpa [RTerm.subst, hshift, List.length_cons, hlen₂, Nat.add_assoc] using
          HasType.subst_none V (‹HasType _ _ _ _ _›) (P := some A₁ :: some B₁ :: P₂) (by simp only [List.cons_append, e₂]))
    · exact .letPair (splitOpt_append_mk hP hΓ) (wireSplit_append_right Δ_V hws)
        (hlen₁ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₁)
        (by simpa [RTerm.subst, hshift, List.length_cons, hlen₂, Nat.add_assoc] using
          ih₂ (P := some A₁ :: some B₁ :: P₂) (by simp only [List.cons_append, e₂]))
  | cif hs hws _ _ _ ihc ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
    · exact .cif (splitOpt_append_mk hP hΓ) (wireSplit_append_left Δ_V hws)
        (hlen₁ ▸ ihc e₁) (hlen₂ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₂)
        (hlen₂ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₂)
    · exact .cif (splitOpt_append_mk hP hΓ) (wireSplit_append_right Δ_V hws)
        (hlen₁ ▸ HasType.subst_none V (‹HasType _ _ _ _ _›) e₁)
        (hlen₂ ▸ ih₁ e₂) (hlen₂ ▸ ih₂ e₂)
  | meas _ ih =>
    intro P Γ₀ e; exact .meas (ih e)
  | wirePerm hp _ ih =>
    intro P Γ₀ e
    exact .wirePerm (hp.append_right Δ_V) (ih e)

theorem validWires_perm {n : Nat} {Δ Δ' : List Nat} (hp : List.Perm Δ Δ')
    (h : ValidWires n Δ) : ValidWires n Δ' :=
  ⟨hp.nodup_iff.mp h.1, fun q hq => h.2 q (hp.symm.subset hq)⟩

theorem wireSplit_validWires {n : Nat} {Δ Δ₁ Δ₂ : List Nat}
    (hws : WireSplit Δ Δ₁ Δ₂) (hvw : ValidWires n Δ) :
    ValidWires n Δ₁ ∧ ValidWires n Δ₂ ∧ (∀ q ∈ Δ₁, q ∉ Δ₂) := by
  induction hws with
  | nil => exact ⟨⟨.nil, fun _ h => by simp at h⟩, ⟨.nil, fun _ h => by simp at h⟩, fun _ h => by simp at h⟩
  | @left q Δ Δ₁ Δ₂ hws ih =>
    have hnod : q ∉ Δ ∧ Δ.Nodup := List.nodup_cons.mp hvw.1
    have hlt : q < n ∧ ∀ x ∈ Δ, x < n := ⟨hvw.2 q List.mem_cons_self, fun x hx => hvw.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨⟨hn₁, hl₁⟩, ⟨hn₂, hl₂⟩, hdisj⟩ := ih ⟨hnod.2, hlt.2⟩
    have hperm := wireSplit_perm_append hws
    have hq₁ : q ∉ Δ₁ := fun h => hnod.1 (hperm.subset (List.mem_append_left Δ₂ h))
    have hq₂ : q ∉ Δ₂ := fun h => hnod.1 (hperm.subset (List.mem_append_right Δ₁ h))
    refine ⟨⟨List.nodup_cons.mpr ⟨hq₁, hn₁⟩, fun x hx => ?_⟩, ⟨hn₂, hl₂⟩, fun x hx => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx; exact hlt.1; exact hl₁ x hx
    · rcases List.mem_cons.mp hx with rfl | hx; exact hq₂; exact hdisj x hx
  | @right q Δ Δ₁ Δ₂ hws ih =>
    have hnod : q ∉ Δ ∧ Δ.Nodup := List.nodup_cons.mp hvw.1
    have hlt : q < n ∧ ∀ x ∈ Δ, x < n := ⟨hvw.2 q List.mem_cons_self, fun x hx => hvw.2 x (List.mem_cons_of_mem _ hx)⟩
    obtain ⟨⟨hn₁, hl₁⟩, ⟨hn₂, hl₂⟩, hdisj⟩ := ih ⟨hnod.2, hlt.2⟩
    have hperm := wireSplit_perm_append hws
    have hq₁ : q ∉ Δ₁ := fun h => hnod.1 (hperm.subset (List.mem_append_left Δ₂ h))
    have hq₂ : q ∉ Δ₂ := fun h => hnod.1 (hperm.subset (List.mem_append_right Δ₁ h))
    refine ⟨⟨hn₁, hl₁⟩, ⟨List.nodup_cons.mpr ⟨hq₂, hn₂⟩, fun x hx => ?_⟩, fun x hx hmem => ?_⟩
    · rcases List.mem_cons.mp hx with rfl | hx; exact hlt.1; exact hl₂ x hx
    · rcases List.mem_cons.mp hmem with rfl | hmem; exact hq₁ hx; exact hdisj x hx hmem

theorem validWires_split_append {n : Nat} {Δ₁ Δ₂ : List Nat}
    (h : ValidWires n (Δ₁ ++ Δ₂)) :
    ValidWires n Δ₁ ∧ ValidWires n Δ₂ ∧ (∀ q ∈ Δ₁, q ∉ Δ₂) := by
  have hnd := List.nodup_append.mp h.1
  exact ⟨⟨hnd.1, fun q hq => h.2 q (List.mem_append_left _ hq)⟩,
         ⟨hnd.2.1, fun q hq => h.2 q (List.mem_append_right _ hq)⟩,
         fun q hq hq2 => hnd.2.2 q hq q hq2 rfl⟩

theorem validWires_append {n : Nat} {Δ₁ Δ₂ : List Nat}
    (h₁ : ValidWires n Δ₁) (h₂ : ValidWires n Δ₂) (hdisj : ∀ q ∈ Δ₁, q ∉ Δ₂) :
    ValidWires n (Δ₁ ++ Δ₂) := by
  refine ⟨?_, fun q hq => ?_⟩
  · exact List.nodup_append.mpr ⟨h₁.1, h₂.1, fun a ha b hb e => hdisj a ha (e ▸ hb)⟩
  · rcases List.mem_append.mp hq with hq | hq
    · exact h₁.2 q hq
    · exact h₂.2 q hq

theorem HasType.nil_inv_var {n Δ k A} (h : HasType n [] Δ (.var k) A) : False := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.var k = t at h
  induction h with
  | var hs => subst hΓ; cases ht; cases ‹Nat› <;> exact hs
  | wirePerm _ _ ih => exact ih hΓ ht
  | _ => cases ht

theorem HasType.nil_inv_wire {n Δ q A} (h : HasType n [] Δ (.wire q) A) :
    A = Q ∧ q < n ∧ List.Perm [q] Δ := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.wire q = t at h
  induction h with
  | wire _ hq => subst hΓ; cases ht; exact ⟨rfl, hq, .refl _⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, hq, hp'⟩ := ih hΓ ht
    exact ⟨rfl, hq, hp'.trans hp⟩
  | _ => cases ht

theorem HasType.nil_inv_unit {n Δ A} (h : HasType n [] Δ .unit A) :
    A = .one ∧ Δ = [] := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.unit = t at h
  induction h with
  | unit => subst hΓ; cases ht; exact ⟨rfl, rfl⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, rfl⟩ := ih hΓ ht
    exact ⟨rfl, (List.Perm.nil_eq hp).symm⟩
  | _ => cases ht

theorem HasType.nil_inv_bconst {n Δ b A} (h : HasType n [] Δ (.bconst b) A) :
    A = .bit ∧ Δ = [] := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.bconst b = t at h
  induction h with
  | bconst => subst hΓ; cases ht; exact ⟨rfl, rfl⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, rfl⟩ := ih hΓ ht
    exact ⟨rfl, (List.Perm.nil_eq hp).symm⟩
  | _ => cases ht

theorem HasType.nil_inv_ket {n Δ b A} (h : HasType n [] Δ (.ket b) A) :
    A = Q ∧ Δ = [] := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.ket b = t at h
  induction h with
  | ket => subst hΓ; cases ht; exact ⟨rfl, rfl⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, rfl⟩ := ih hΓ ht
    exact ⟨rfl, (List.Perm.nil_eq hp).symm⟩
  | _ => cases ht

theorem HasType.nil_inv_pair {n Δ M N C} (h : HasType n [] Δ (.pair M N) C) :
    ∃ A B Δ₁ Δ₂, C = .tensor A B ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧
      HasType n [] Δ₁ M A ∧ HasType n [] Δ₂ N B := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.pair M N = t at h
  induction h with
  | pair hs hws hM hN =>
    subst hΓ; cases ht; cases hs
    exact ⟨_, _, _, _, rfl, wireSplit_perm_append hws, hM, hN⟩
  | wirePerm hp _ ih =>
    obtain ⟨A, B, Δ₁, Δ₂, rfl, hp', hM, hN⟩ := ih hΓ ht
    exact ⟨A, B, Δ₁, Δ₂, rfl, hp'.trans hp, hM, hN⟩
  | _ => cases ht

theorem HasType.nil_inv_lam {n Δ A' M C} (h : HasType n [] Δ (.lam A' M) C) :
    ∃ B, C = .arr A' B ∧ HasType n [some A'] Δ M B := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.lam A' M = t at h
  induction h with
  | lam hM => subst hΓ; cases ht; exact ⟨_, rfl, hM⟩
  | wirePerm hp _ ih =>
    obtain ⟨B, rfl, hM⟩ := ih hΓ ht
    exact ⟨B, rfl, .wirePerm hp hM⟩
  | _ => cases ht

theorem HasType.nil_inv_app {n Δ M N B} (h : HasType n [] Δ (.app M N) B) :
    ∃ A Δ₁ Δ₂, List.Perm (Δ₁ ++ Δ₂) Δ ∧
      HasType n [] Δ₁ M (.arr A B) ∧ HasType n [] Δ₂ N A := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.app M N = t at h
  induction h with
  | app hs hws hM hN =>
    subst hΓ; cases ht; cases hs
    exact ⟨_, _, _, wireSplit_perm_append hws, hM, hN⟩
  | wirePerm hp _ ih =>
    obtain ⟨A, Δ₁, Δ₂, hp', hM, hN⟩ := ih hΓ ht
    exact ⟨A, Δ₁, Δ₂, hp'.trans hp, hM, hN⟩
  | _ => cases ht

theorem HasType.nil_inv_letUnit {n Δ M N C} (h : HasType n [] Δ (.letUnit M N) C) :
    ∃ Δ₁ Δ₂, List.Perm (Δ₁ ++ Δ₂) Δ ∧ HasType n [] Δ₁ M .one ∧ HasType n [] Δ₂ N C := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.letUnit M N = t at h
  induction h with
  | letUnit hs hws hM hN =>
    subst hΓ; cases ht; cases hs
    exact ⟨_, _, wireSplit_perm_append hws, hM, hN⟩
  | wirePerm hp _ ih =>
    obtain ⟨Δ₁, Δ₂, hp', hM, hN⟩ := ih hΓ ht
    exact ⟨Δ₁, Δ₂, hp'.trans hp, hM, hN⟩
  | _ => cases ht

theorem HasType.nil_inv_letPair {n Δ M N C} (h : HasType n [] Δ (.letPair M N) C) :
    ∃ A B Δ₁ Δ₂, List.Perm (Δ₁ ++ Δ₂) Δ ∧
      HasType n [] Δ₁ M (.tensor A B) ∧ HasType n [some A, some B] Δ₂ N C := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.letPair M N = t at h
  induction h with
  | letPair hs hws hM hN =>
    subst hΓ; cases ht; cases hs
    exact ⟨_, _, _, _, wireSplit_perm_append hws, hM, hN⟩
  | wirePerm hp _ ih =>
    obtain ⟨A, B, Δ₁, Δ₂, hp', hM, hN⟩ := ih hΓ ht
    exact ⟨A, B, Δ₁, Δ₂, hp'.trans hp, hM, hN⟩
  | _ => cases ht

theorem HasType.nil_inv_cif {n Δ C M₁ M₂ A} (h : HasType n [] Δ (.cif C M₁ M₂) A) :
    ∃ Δ₁ Δ₂, List.Perm (Δ₁ ++ Δ₂) Δ ∧
      HasType n [] Δ₁ C .bit ∧ HasType n [] Δ₂ M₁ A ∧ HasType n [] Δ₂ M₂ A := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.cif C M₁ M₂ = t at h
  induction h with
  | cif hs hws hC h₁ h₂ =>
    subst hΓ; cases ht; cases hs
    exact ⟨_, _, wireSplit_perm_append hws, hC, h₁, h₂⟩
  | wirePerm hp _ ih =>
    obtain ⟨Δ₁, Δ₂, hp', hC, h₁, h₂⟩ := ih hΓ ht
    exact ⟨Δ₁, Δ₂, hp'.trans hp, hC, h₁, h₂⟩
  | _ => cases ht

theorem HasType.nil_inv_meas {n Δ M A} (h : HasType n [] Δ (.meas M) A) :
    A = .bit ∧ HasType n [] Δ M Q := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.meas M = t at h
  induction h with
  | meas hM => subst hΓ; cases ht; exact ⟨rfl, hM⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, hM⟩ := ih hΓ ht
    exact ⟨rfl, .wirePerm hp hM⟩
  | _ => cases ht

theorem HasType.nil_inv_whileVal {n Δ X S A} (h : HasType n [] Δ (.whileVal X S) A) :
    A = .arr X X ∧ Δ = [] ∧ X.fo = true ∧ HasType n [some X] [] S (.tensor .bit X) := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.whileVal X S = t at h
  induction h with
  | whileVal _ hfo hS => subst hΓ; cases ht; exact ⟨rfl, rfl, hfo, hS⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, rfl, hfo, hS⟩ := ih hΓ ht
    exact ⟨rfl, (List.Perm.nil_eq hp).symm, hfo, hS⟩
  | _ => cases ht

theorem HasType.nil_inv_gateVal {n Δ k c A} (h : HasType n [] Δ (.gateVal k c) A) :
    A = .arr (qTupleTy k) (qTupleTy k) ∧ Δ = [] := by
  generalize hΓ : ([] : List (Option Ty)) = Γ at h
  generalize ht : RTerm.gateVal k c = t at h
  induction h with
  | gateVal => subst hΓ; cases ht; exact ⟨rfl, rfl⟩
  | wirePerm hp _ ih =>
    obtain ⟨rfl, rfl⟩ := ih hΓ ht
    exact ⟨rfl, (List.Perm.nil_eq hp).symm⟩
  | _ => cases ht

theorem wireSplit_of_perm_append : ∀ (Δ₁ Δ₂ : List Nat), WireSplit (Δ₁ ++ Δ₂) Δ₁ Δ₂
  | [], Δ₂ => by
    induction Δ₂ with
    | nil => exact .nil
    | cons _ _ ih => exact .right ih
  | _ :: Δ₁, Δ₂ => .left (wireSplit_of_perm_append Δ₁ Δ₂)

/-- Evaluation context decomposition and linear replacement lemma. -/
theorem EvalCtx.replace_typing (E : EvalCtx) :
    ∀ {n Δ R A}, ValidWires n Δ → HasType n [] Δ (E.plug R) A →
      ∃ Δ₁ Δ₂ B, List.Perm (Δ₁ ++ Δ₂) Δ ∧ ValidWires n Δ₁ ∧ ValidWires n Δ₂ ∧
        (∀ q ∈ Δ₁, q ∉ Δ₂) ∧ HasType n [] Δ₁ R B ∧
        (∀ {n' Δ₁' R'}, n ≤ n' → ValidWires n' Δ₁' → (∀ q ∈ Δ₁', q ∉ Δ₂) →
          HasType n' [] Δ₁' R' B →
          ValidWires n' (Δ₁' ++ Δ₂) ∧ HasType n' [] (Δ₁' ++ Δ₂) (E.plug R') A) := by
  induction E with
  | hole =>
    intro n Δ R A hvw ht
    refine ⟨Δ, [], A, by simp, hvw, ⟨.nil, fun _ h => by simp at h⟩, fun _ _ h => by simp at h, ht, ?_⟩
    intro n' Δ₁' R' _ hvw' _ ht'
    simpa using ⟨hvw', ht'⟩
  | appL E N ih =>
    intro n Δ R A hvw ht
    obtain ⟨B, Δ_f, Δ_x, hperm, hf, hx⟩ := ht.nil_inv_app
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_f, hvw_x, hdisj_fx⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_f hf
    refine ⟨Δ₁, Δ₂ ++ Δ_x, C, ?_, hvw₁, validWires_append hvw₂ hvw_x (fun q hq => hdisj_fx q (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · exact (List.append_assoc _ _ _).symm ▸ (hp₁₂.append_right Δ_x).trans hperm
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_fx q (hp₁₂.subset (List.mem_append_left _ hq)) h
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      have hdisj_12' : ∀ q ∈ Δ₁', q ∉ Δ₂ := fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' hdisj_12' hR'
      have hvw_x' : ValidWires n' Δ_x := ⟨hvw_x.1, fun q hq => Nat.lt_of_lt_of_le (hvw_x.2 q hq) hle⟩
      have hdisj_Ex : ∀ q ∈ Δ₁' ++ Δ₂, q ∉ Δ_x := by
        intro q hq hqx
        rcases List.mem_append.mp hq with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqx)
        · exact hdisj_fx q (hp₁₂.subset (List.mem_append_right _ h2)) hqx
      refine ⟨?_, ?_⟩
      · simpa [List.append_assoc] using validWires_append hvwE hvw_x' hdisj_Ex
      · simpa [EvalCtx.plug, List.append_assoc] using
          HasType.app .nil (wireSplit_of_perm_append (Δ₁' ++ Δ₂) Δ_x) hE (hx.weakenHeap hle)
  | appR V _ E ih =>
    intro n Δ R A hvw ht
    obtain ⟨B, Δ_f, Δ_x, hperm, hf, hx⟩ := ht.nil_inv_app
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_f, hvw_x, hdisj_fx⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_x hx
    refine ⟨Δ₁, Δ₂ ++ Δ_f, C, ?_, hvw₁, validWires_append hvw₂ hvw_f (fun q hq hqf => hdisj_fx q hqf (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · have hp1 : List.Perm (Δ₁ ++ (Δ₂ ++ Δ_f)) (Δ_f ++ (Δ₁ ++ Δ₂)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      exact hp1.trans ((List.Perm.append_left Δ_f hp₁₂).trans hperm)
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_fx q h (hp₁₂.subset (List.mem_append_left _ hq))
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      have hdisj_12' : ∀ q ∈ Δ₁', q ∉ Δ₂ := fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' hdisj_12' hR'
      have hvw_f' : ValidWires n' Δ_f := ⟨hvw_f.1, fun q hq => Nat.lt_of_lt_of_le (hvw_f.2 q hq) hle⟩
      have hdisj_fE : ∀ q ∈ Δ_f, q ∉ Δ₁' ++ Δ₂ := by
        intro q hqf hqE
        rcases List.mem_append.mp hqE with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqf)
        · exact hdisj_fx q hqf (hp₁₂.subset (List.mem_append_right _ h2))
      have hpermOut : List.Perm (Δ_f ++ (Δ₁' ++ Δ₂)) (Δ₁' ++ (Δ₂ ++ Δ_f)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm : List.Perm (Δ_f ++ (Δ₁' ++ Δ₂)) ((Δ₁' ++ Δ₂) ++ Δ_f))
      refine ⟨validWires_perm hpermOut (validWires_append hvw_f' hvwE hdisj_fE), ?_⟩
      exact .wirePerm hpermOut (.app .nil (wireSplit_of_perm_append Δ_f (Δ₁' ++ Δ₂)) (hf.weakenHeap hle) hE)
  | pairL E N ih =>
    intro n Δ R A hvw ht
    obtain ⟨A₁, A₂, Δ_l, Δ_r, rfl, hperm, hl, hr⟩ := ht.nil_inv_pair
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_l, hvw_r, hdisj_lr⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_l hl
    refine ⟨Δ₁, Δ₂ ++ Δ_r, C, ?_, hvw₁, validWires_append hvw₂ hvw_r (fun q hq => hdisj_lr q (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · exact (List.append_assoc _ _ _).symm ▸ (hp₁₂.append_right Δ_r).trans hperm
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_lr q (hp₁₂.subset (List.mem_append_left _ hq)) h
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' (fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)) hR'
      have hvw_r' : ValidWires n' Δ_r := ⟨hvw_r.1, fun q hq => Nat.lt_of_lt_of_le (hvw_r.2 q hq) hle⟩
      have hdisj_Er : ∀ q ∈ Δ₁' ++ Δ₂, q ∉ Δ_r := by
        intro q hq hqr
        rcases List.mem_append.mp hq with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqr)
        · exact hdisj_lr q (hp₁₂.subset (List.mem_append_right _ h2)) hqr
      refine ⟨by simpa [List.append_assoc] using validWires_append hvwE hvw_r' hdisj_Er, ?_⟩
      simpa [EvalCtx.plug, List.append_assoc] using
        HasType.pair .nil (wireSplit_of_perm_append (Δ₁' ++ Δ₂) Δ_r) hE (hr.weakenHeap hle)
  | pairR V _ E ih =>
    intro n Δ R A hvw ht
    obtain ⟨A₁, A₂, Δ_l, Δ_r, rfl, hperm, hl, hr⟩ := ht.nil_inv_pair
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_l, hvw_r, hdisj_lr⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_r hr
    refine ⟨Δ₁, Δ₂ ++ Δ_l, C, ?_, hvw₁, validWires_append hvw₂ hvw_l (fun q hq hql => hdisj_lr q hql (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · have hp1 : List.Perm (Δ₁ ++ (Δ₂ ++ Δ_l)) (Δ_l ++ (Δ₁ ++ Δ₂)) := by
        rw [← List.append_assoc]; exact List.perm_append_comm
      exact hp1.trans ((List.Perm.append_left Δ_l hp₁₂).trans hperm)
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_lr q h (hp₁₂.subset (List.mem_append_left _ hq))
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' (fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)) hR'
      have hvw_l' : ValidWires n' Δ_l := ⟨hvw_l.1, fun q hq => Nat.lt_of_lt_of_le (hvw_l.2 q hq) hle⟩
      have hdisj_lE : ∀ q ∈ Δ_l, q ∉ Δ₁' ++ Δ₂ := by
        intro q hql hqE
        rcases List.mem_append.mp hqE with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hql)
        · exact hdisj_lr q hql (hp₁₂.subset (List.mem_append_right _ h2))
      have hpermOut : List.Perm (Δ_l ++ (Δ₁' ++ Δ₂)) (Δ₁' ++ (Δ₂ ++ Δ_l)) := by
        simpa [List.append_assoc] using
          (List.perm_append_comm : List.Perm (Δ_l ++ (Δ₁' ++ Δ₂)) ((Δ₁' ++ Δ₂) ++ Δ_l))
      refine ⟨validWires_perm hpermOut (validWires_append hvw_l' hvwE hdisj_lE), ?_⟩
      exact .wirePerm hpermOut (.pair .nil (wireSplit_of_perm_append Δ_l (Δ₁' ++ Δ₂)) (hl.weakenHeap hle) hE)
  | letUnit E N ih =>
    intro n Δ R A hvw ht
    obtain ⟨Δ_l, Δ_r, hperm, hl, hr⟩ := ht.nil_inv_letUnit
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_l, hvw_r, hdisj_lr⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_l hl
    refine ⟨Δ₁, Δ₂ ++ Δ_r, C, ?_, hvw₁, validWires_append hvw₂ hvw_r (fun q hq => hdisj_lr q (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · exact (List.append_assoc _ _ _).symm ▸ (hp₁₂.append_right Δ_r).trans hperm
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_lr q (hp₁₂.subset (List.mem_append_left _ hq)) h
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' (fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)) hR'
      have hvw_r' : ValidWires n' Δ_r := ⟨hvw_r.1, fun q hq => Nat.lt_of_lt_of_le (hvw_r.2 q hq) hle⟩
      have hdisj_Er : ∀ q ∈ Δ₁' ++ Δ₂, q ∉ Δ_r := by
        intro q hq hqr
        rcases List.mem_append.mp hq with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqr)
        · exact hdisj_lr q (hp₁₂.subset (List.mem_append_right _ h2)) hqr
      refine ⟨by simpa [List.append_assoc] using validWires_append hvwE hvw_r' hdisj_Er, ?_⟩
      simpa [EvalCtx.plug, List.append_assoc] using
        HasType.letUnit .nil (wireSplit_of_perm_append (Δ₁' ++ Δ₂) Δ_r) hE (hr.weakenHeap hle)
  | letPair E N ih =>
    intro n Δ R A hvw ht
    obtain ⟨A₁, A₂, Δ_l, Δ_r, hperm, hl, hr⟩ := ht.nil_inv_letPair
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_l, hvw_r, hdisj_lr⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_l hl
    refine ⟨Δ₁, Δ₂ ++ Δ_r, C, ?_, hvw₁, validWires_append hvw₂ hvw_r (fun q hq => hdisj_lr q (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · exact (List.append_assoc _ _ _).symm ▸ (hp₁₂.append_right Δ_r).trans hperm
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_lr q (hp₁₂.subset (List.mem_append_left _ hq)) h
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' (fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)) hR'
      have hvw_r' : ValidWires n' Δ_r := ⟨hvw_r.1, fun q hq => Nat.lt_of_lt_of_le (hvw_r.2 q hq) hle⟩
      have hdisj_Er : ∀ q ∈ Δ₁' ++ Δ₂, q ∉ Δ_r := by
        intro q hq hqr
        rcases List.mem_append.mp hq with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqr)
        · exact hdisj_lr q (hp₁₂.subset (List.mem_append_right _ h2)) hqr
      refine ⟨by simpa [List.append_assoc] using validWires_append hvwE hvw_r' hdisj_Er, ?_⟩
      simpa [EvalCtx.plug, List.append_assoc] using
        HasType.letPair .nil (wireSplit_of_perm_append (Δ₁' ++ Δ₂) Δ_r) hE (hr.weakenHeap hle)
  | cif E M₁ M₂ ih =>
    intro n Δ R A hvw ht
    obtain ⟨Δ_l, Δ_r, hperm, hl, h₁, h₂⟩ := ht.nil_inv_cif
    have hvw_split := validWires_perm hperm.symm hvw
    obtain ⟨hvw_l, hvw_r, hdisj_lr⟩ := validWires_split_append hvw_split
    obtain ⟨Δ₁, Δ₂, C, hp₁₂, hvw₁, hvw₂, hdisj₁₂, hR, hrep⟩ := ih hvw_l hl
    refine ⟨Δ₁, Δ₂ ++ Δ_r, C, ?_, hvw₁, validWires_append hvw₂ hvw_r (fun q hq => hdisj_lr q (hp₁₂.subset (List.mem_append_right _ hq))), ?_, hR, ?_⟩
    · exact (List.append_assoc _ _ _).symm ▸ (hp₁₂.append_right Δ_r).trans hperm
    · intro q hq hmem
      rcases List.mem_append.mp hmem with h | h
      · exact hdisj₁₂ q hq h
      · exact hdisj_lr q (hp₁₂.subset (List.mem_append_left _ hq)) h
    · intro n' Δ₁' R' hle hvw₁' hdisj' hR'
      obtain ⟨hvwE, hE⟩ := hrep hle hvw₁' (fun q hq h2 => hdisj' q hq (List.mem_append_left _ h2)) hR'
      have hvw_r' : ValidWires n' Δ_r := ⟨hvw_r.1, fun q hq => Nat.lt_of_lt_of_le (hvw_r.2 q hq) hle⟩
      have hdisj_Er : ∀ q ∈ Δ₁' ++ Δ₂, q ∉ Δ_r := by
        intro q hq hqr
        rcases List.mem_append.mp hq with h1 | h2
        · exact hdisj' q h1 (List.mem_append_right _ hqr)
        · exact hdisj_lr q (hp₁₂.subset (List.mem_append_right _ h2)) hqr
      refine ⟨by simpa [List.append_assoc] using validWires_append hvwE hvw_r' hdisj_Er, ?_⟩
      simpa [EvalCtx.plug, List.append_assoc] using
        HasType.cif .nil (wireSplit_of_perm_append (Δ₁' ++ Δ₂) Δ_r) hE (h₁.weakenHeap hle) (h₂.weakenHeap hle)
  | meas E ih =>
    intro n Δ R A hvw ht
    obtain ⟨rfl, hm⟩ := ht.nil_inv_meas
    obtain ⟨Δ₁, Δ₂, B, hperm, hvw₁, hvw₂, hdisj, hR, hrep⟩ := ih hvw hm
    exact ⟨Δ₁, Δ₂, B, hperm, hvw₁, hvw₂, hdisj, hR, fun hle hvw' hdisj' hR' =>
      let ⟨hvwE, hE⟩ := hrep hle hvw' hdisj' hR'
      ⟨hvwE, .meas hE⟩⟩

/-- **Type & linear wire preservation (`qc_subject_reduction`)**:
every small-step transition preserves closed typing and linear wire well-formedness. -/
theorem qc_subject_reduction {K : Type} [Scalar K] [GateInterp K]
    {lbl : QCLabel} {cfg cfg' : QCConfig K} {Δ : List Nat} {A : Ty}
    (hwf : cfg.WF Δ A) (hstep : QCStep K lbl cfg cfg') :
    ∃ Δ', cfg'.WF Δ' A := by
  rcases hwf with ⟨hvw, ht⟩
  cases hstep with
  | beta E B M V _ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨D, Δ_f, Δ_v, hperm, hf, hv⟩ := hR.nil_inv_app
    obtain ⟨C', eArr, hbody⟩ := hf.nil_inv_lam
    cases eArr
    have hsub : HasType _ [] Δ₁ (M.subst0 V) C :=
      .wirePerm hperm (by simpa [RTerm.subst0] using hv.subst_closed hbody (P := []) rfl)
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj hsub⟩
  | letUnit E N =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨Δ_u, Δ_n, hperm, hu, hn⟩ := hR.nil_inv_letUnit
    obtain ⟨_, rfl⟩ := hu.nil_inv_unit
    have hN' : HasType _ [] Δ₁ N C := .wirePerm (by simpa using hperm) hn
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj hN'⟩
  | letPair E V₁ V₂ N _ _ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨A₁, A₂, Δ_p, Δ_n, hperm, hp, hn⟩ := hR.nil_inv_letPair
    obtain ⟨B₁, B₂, Δ_v₁, Δ_v₂, eTens, hpp, hv₁, hv₂⟩ := hp.nil_inv_pair
    cases eTens
    have hsub1 : HasType _ [some A₂] (Δ_n ++ Δ_v₁) (N.subst 0 V₁) C :=
      hv₁.subst_closed hn (P := []) rfl
    have hsub2 : HasType _ [] ((Δ_n ++ Δ_v₁) ++ Δ_v₂) (N.substPair V₁ V₂) C :=
      hv₂.subst_closed hsub1 (P := []) rfl
    have hpermAll : List.Perm ((Δ_n ++ Δ_v₁) ++ Δ_v₂) Δ₁ := by
      rw [List.append_assoc]
      exact (List.perm_append_comm).trans ((hpp.append_right Δ_n).trans hperm)
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj (.wirePerm hpermAll hsub2)⟩
  | ifTrue E M₁ M₂ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨Δ_c, Δ_m, hperm, hc, h₁, _⟩ := hR.nil_inv_cif
    obtain ⟨_, rfl⟩ := hc.nil_inv_bconst
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj (.wirePerm (by simpa using hperm) h₁)⟩
  | ifFalse E M₁ M₂ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨Δ_c, Δ_m, hperm, hc, _, h₂⟩ := hR.nil_inv_cif
    obtain ⟨_, rfl⟩ := hc.nil_inv_bconst
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj (.wirePerm (by simpa using hperm) h₂)⟩
  | @whileUnfold n _ E X S V _ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨D, Δ_w, Δ_v, hperm, hw, hv⟩ := hR.nil_inv_app
    obtain ⟨eArr, rfl, hfo, hS⟩ := hw.nil_inv_whileVal
    cases eArr
    have hS' : HasType n [] Δ_v (S.subst0 V) (.tensor .bit X) := by
      simpa [RTerm.subst0] using hv.subst_closed hS (P := []) rfl
    have hbody : HasType n [some .bit, some X] []
        (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1)) X :=
      .cif (.left (.right .nil)) .nil (.var ⟨rfl, trivial⟩)
        (.app (.none (.right .nil)) .nil (.whileVal trivial hfo hS) (.var ⟨rfl, trivial⟩))
        (.var ⟨rfl, trivial⟩)
    have hunfold : HasType n [] Δ₁
        (.letPair (S.subst0 V) (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1))) X :=
      .wirePerm (by simpa using hperm)
        (.letPair .nil (by simpa using wireSplit_of_perm_append Δ_v []) hS' hbody)
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj hunfold⟩
  | @allocKet n _ E b =>
    obtain ⟨Δ₁, Δ₂, C, _, _, hvw₂, _, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨rfl, rfl⟩ := hR.nil_inv_ket
    have hvw' : ValidWires (n + 1) [n] := ⟨by simp, fun q hq => by
      simp only [List.mem_singleton] at hq; subst hq; omega⟩
    have hdisj' : ∀ q ∈ [n], q ∉ Δ₂ := fun q hq hmem => by
      simp only [List.mem_singleton] at hq; subst hq
      exact Nat.lt_irrefl _ (hvw₂.2 _ hmem)
    exact ⟨[n] ++ Δ₂, hrep (Nat.le_succ _) hvw' hdisj' (.wire trivial (Nat.lt_succ_self _))⟩
  | applyUnitary E k c V ws _ _ _ =>
    obtain ⟨Δ₁, Δ₂, C, _, hvw₁, _, hdisj, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨D, Δ_g, Δ_v, hperm, hg, hv⟩ := hR.nil_inv_app
    obtain ⟨eArr, rfl⟩ := hg.nil_inv_gateVal
    cases eArr
    exact ⟨Δ₁ ++ Δ₂, hrep (Nat.le_refl _) hvw₁ hdisj (.wirePerm (by simpa using hperm) hv)⟩
  | meas E q hq b =>
    obtain ⟨Δ₁, Δ₂, C, _, _, _, _, hR, hrep⟩ := E.replace_typing hvw ht
    obtain ⟨rfl, _⟩ := hR.nil_inv_meas
    exact ⟨[] ++ Δ₂, hrep (Nat.le_refl _) ⟨.nil, fun _ h => by simp at h⟩
      (fun _ h => by simp at h) (.bconst trivial)⟩

/-! ## Canonical forms, unique decomposition, and `qc_progress` -/

section Progress

/-- The eight redex shapes of `QCStep`. -/
inductive IsRedex (n : Nat) : RTerm → Prop where
  | beta (A : Ty) (M V : RTerm) (hV : IsVal V) : IsRedex n (.app (.lam A M) V)
  | letUnit (N : RTerm) : IsRedex n (.letUnit .unit N)
  | letPair (V₁ V₂ N : RTerm) (h₁ : IsVal V₁) (h₂ : IsVal V₂) :
      IsRedex n (.letPair (.pair V₁ V₂) N)
  | cif (b : Bool) (M₁ M₂ : RTerm) : IsRedex n (.cif (.bconst b) M₁ M₂)
  | whileUnfold (X : Ty) (S V : RTerm) (hV : IsVal V) : IsRedex n (.app (.whileVal X S) V)
  | ket (b : Bool) : IsRedex n (.ket b)
  | gateApp (k : Nat) (c : Circ k) (V : RTerm) (ws : List Nat)
      (hws : wireList? V = some ws) (hlen : ws.length = k) (hvw : ValidWires n ws) :
      IsRedex n (.app (.gateVal k c) V)
  | meas (q : Nat) (hq : q < n) : IsRedex n (.meas (.wire q))

theorem isRedex_not_isVal {n : Nat} {R : RTerm} (hr : IsRedex n R) : ¬ IsVal R := by
  intro hv
  cases hr <;> cases hv

theorem isVal_plug_eq {E : EvalCtx} {R : RTerm} (hr : IsRedex n R) : ¬ IsVal (E.plug R) := by
  induction E with
  | hole => exact isRedex_not_isVal hr
  | appL _ _ _ | appR _ _ _ _ | letUnit _ _ _ | letPair _ _ _ | cif _ _ _ _ | meas _ _ =>
    intro hv; cases hv
  | pairL E N ih =>
    intro hv; cases hv with | pair hv₁ _ => exact ih hv₁
  | pairR V _ E ih =>
    intro hv; cases hv with | pair _ hv₂ => exact ih hv₂

/-- Canonical forms of closed values for every runtime type. -/
theorem canonical_one {n Δ V} (hv : IsVal V) (ht : HasType n [] Δ V .one) : V = .unit := by
  cases hv with
  | unit => rfl
  | wire q => cases (ht.nil_inv_wire).1
  | bconst b => cases (ht.nil_inv_bconst).1
  | pair => obtain ⟨_, _, _, _, h, _⟩ := ht.nil_inv_pair; cases h
  | lam => obtain ⟨_, h, _⟩ := ht.nil_inv_lam; cases h
  | whileVal => cases (ht.nil_inv_whileVal).1
  | gateVal => cases (ht.nil_inv_gateVal).1

theorem canonical_bit {n Δ V} (hv : IsVal V) (ht : HasType n [] Δ V .bit) :
    ∃ b, V = .bconst b := by
  cases hv with
  | bconst b => exact ⟨b, rfl⟩
  | wire q => cases (ht.nil_inv_wire).1
  | unit => cases (ht.nil_inv_unit).1
  | pair => obtain ⟨_, _, _, _, h, _⟩ := ht.nil_inv_pair; cases h
  | lam => obtain ⟨_, h, _⟩ := ht.nil_inv_lam; cases h
  | whileVal => cases (ht.nil_inv_whileVal).1
  | gateVal => cases (ht.nil_inv_gateVal).1

theorem canonical_Q {n Δ V} (hv : IsVal V) (ht : HasType n [] Δ V Q) :
    ∃ q, q < n ∧ V = .wire q := by
  cases hv with
  | wire q => exact ⟨q, (ht.nil_inv_wire).2.1, rfl⟩
  | unit => cases (ht.nil_inv_unit).1
  | bconst b => cases (ht.nil_inv_bconst).1
  | pair => obtain ⟨_, _, _, _, h, _⟩ := ht.nil_inv_pair; cases h
  | lam => obtain ⟨_, h, _⟩ := ht.nil_inv_lam; cases h
  | whileVal => cases (ht.nil_inv_whileVal).1
  | gateVal => cases (ht.nil_inv_gateVal).1

theorem canonical_tensor {n Δ V A B} (hv : IsVal V) (ht : HasType n [] Δ V (.tensor A B)) :
    ∃ V₁ V₂, IsVal V₁ ∧ IsVal V₂ ∧ V = .pair V₁ V₂ := by
  cases hv with
  | pair h₁ h₂ => exact ⟨_, _, h₁, h₂, rfl⟩
  | wire q => cases (ht.nil_inv_wire).1
  | unit => cases (ht.nil_inv_unit).1
  | bconst b => cases (ht.nil_inv_bconst).1
  | lam => obtain ⟨_, h, _⟩ := ht.nil_inv_lam; cases h
  | whileVal => cases (ht.nil_inv_whileVal).1
  | gateVal => cases (ht.nil_inv_gateVal).1

theorem canonical_arr {n Δ V A B} (hv : IsVal V) (ht : HasType n [] Δ V (.arr A B)) :
    (∃ A' M, V = .lam A' M) ∨ (∃ X S, V = .whileVal X S) ∨ (∃ k c, V = .gateVal k c) := by
  cases hv with
  | lam A' M => exact Or.inl ⟨A', M, rfl⟩
  | whileVal X S => exact Or.inr (Or.inl ⟨X, S, rfl⟩)
  | gateVal k c => exact Or.inr (Or.inr ⟨k, c, rfl⟩)
  | wire q => cases (ht.nil_inv_wire).1
  | unit => cases (ht.nil_inv_unit).1
  | bconst b => cases (ht.nil_inv_bconst).1
  | pair => obtain ⟨_, _, _, _, h, _⟩ := ht.nil_inv_pair; cases h

theorem canonical_qTuple {n : Nat} : ∀ (k : Nat) {Δ : List Nat} {V : RTerm},
    ValidWires n Δ → IsVal V → HasType n [] Δ V (qTupleTy k) →
      ∃ ws, wireList? V = some ws ∧ ws.length = k ∧ List.Perm ws Δ := by
  intro k
  match k with
  | 0 =>
    intro Δ V _ hv ht
    have heq := canonical_one hv ht
    subst heq
    exact ⟨[], rfl, rfl, by rw [(ht.nil_inv_unit).2]⟩
  | 1 =>
    intro Δ V _ hv ht
    obtain ⟨q, _, rfl⟩ := canonical_Q hv ht
    exact ⟨[q], rfl, rfl, (ht.nil_inv_wire).2.2⟩
  | k + 2 =>
    intro Δ V hvw hv ht
    obtain ⟨V₁, V₂, hv₁, hv₂, rfl⟩ := canonical_tensor hv ht
    obtain ⟨A, B, Δ₁, Δ₂, hTens, hperm, ht₁, ht₂⟩ := ht.nil_inv_pair
    simp only [qTupleTy] at hTens
    cases hTens
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    have hvw₂ : ValidWires n Δ₂ :=
      ⟨(List.nodup_append.mp hvw_split.1).2.1, fun q hq => hvw_split.2 q (List.mem_append_right _ hq)⟩
    obtain ⟨q, _, rfl⟩ := canonical_Q hv₁ ht₁
    obtain ⟨ws, hws, hlen, hp₂⟩ := canonical_qTuple (k + 1) hvw₂ hv₂ ht₂
    cases ws with
    | nil => simp at hlen
    | cons q' ws' =>
      refine ⟨q :: q' :: ws', ?_, by simpa using hlen, ?_⟩
      · simp [wireList?, hws]
      · exact ((ht₁.nil_inv_wire).2.2.append hp₂).trans hperm

/-- **Existence of evaluation-context decomposition** for closed well-typed terms. -/
theorem qc_decompose_exists {n : Nat} : ∀ {Δ M A},
    ValidWires n Δ → HasType n [] Δ M A →
      IsVal M ∨ ∃ (E : EvalCtx) (R : RTerm), M = E.plug R ∧ IsRedex n R := by
  intro Δ M
  induction M generalizing Δ with
  | var _ => intro A _ ht; exact absurd ht (HasType.nil_inv_var)
  | wire q => intro _ _ _; left; exact .wire q
  | unit => intro _ _ _; left; exact .unit
  | bconst b => intro _ _ _; left; exact .bconst b
  | lam A' M => intro _ _ _; left; exact .lam A' M
  | whileVal X S => intro _ _ _; left; exact .whileVal X S
  | gateVal k c => intro _ _ _; left; exact .gateVal k c
  | ket b => intro _ _ _; right; exact ⟨.hole, .ket b, rfl, .ket b⟩
  | pair M N ihM ihN =>
    intro C hvw ht
    obtain ⟨A, B, Δ₁, Δ₂, rfl, hperm, hM, hN⟩ := ht.nil_inv_pair
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    have hvw₂ : ValidWires n Δ₂ :=
      ⟨(List.nodup_append.mp hvw_split.1).2.1, fun q hq => hvw_split.2 q (List.mem_append_right _ hq)⟩
    rcases ihM hvw₁ hM with hvM | ⟨E, R, rfl, hr⟩
    · rcases ihN hvw₂ hN with hvN | ⟨E, R, rfl, hr⟩
      · left; exact .pair hvM hvN
      · right; exact ⟨.pairR M hvM E, R, rfl, hr⟩
    · right; exact ⟨.pairL E N, R, rfl, hr⟩
  | app M N ihM ihN =>
    intro B hvw ht
    obtain ⟨A, Δ₁, Δ₂, hperm, hM, hN⟩ := ht.nil_inv_app
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    have hvw₂ : ValidWires n Δ₂ :=
      ⟨(List.nodup_append.mp hvw_split.1).2.1, fun q hq => hvw_split.2 q (List.mem_append_right _ hq)⟩
    rcases ihM hvw₁ hM with hvM | ⟨E, R, rfl, hr⟩
    · rcases ihN hvw₂ hN with hvN | ⟨E, R, rfl, hr⟩
      · right
        rcases canonical_arr hvM hM with ⟨A', body, rfl⟩ | ⟨X, S, rfl⟩ | ⟨k, c, rfl⟩
        · exact ⟨.hole, .app (.lam A' body) N, rfl, .beta A' body N hvN⟩
        · exact ⟨.hole, .app (.whileVal X S) N, rfl, .whileUnfold X S N hvN⟩
        · obtain ⟨eArr, rfl⟩ := hM.nil_inv_gateVal
          cases eArr
          obtain ⟨ws, hws, hlen, hp⟩ := canonical_qTuple k hvw₂ hvN hN
          exact ⟨.hole, .app (.gateVal k c) N, rfl, .gateApp k c N ws hws hlen (validWires_perm hp.symm hvw₂)⟩
      · right; exact ⟨.appR M hvM E, R, rfl, hr⟩
    · right; exact ⟨.appL E N, R, rfl, hr⟩
  | letUnit M N ihM _ =>
    intro C hvw ht
    obtain ⟨Δ₁, Δ₂, hperm, hM, _⟩ := ht.nil_inv_letUnit
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    rcases ihM hvw₁ hM with hvM | ⟨E, R, rfl, hr⟩
    · have := canonical_one hvM hM; subst this
      right; exact ⟨.hole, .letUnit .unit N, rfl, .letUnit N⟩
    · right; exact ⟨.letUnit E N, R, rfl, hr⟩
  | letPair M N ihM _ =>
    intro C hvw ht
    obtain ⟨A₁, A₂, Δ₁, Δ₂, hperm, hM, _⟩ := ht.nil_inv_letPair
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    rcases ihM hvw₁ hM with hvM | ⟨E, R, rfl, hr⟩
    · obtain ⟨V₁, V₂, hv₁, hv₂, rfl⟩ := canonical_tensor hvM hM
      right; exact ⟨.hole, .letPair (.pair V₁ V₂) N, rfl, .letPair V₁ V₂ N hv₁ hv₂⟩
    · right; exact ⟨.letPair E N, R, rfl, hr⟩
  | cif C M₁ M₂ ihC _ _ =>
    intro A hvw ht
    obtain ⟨Δ₁, Δ₂, hperm, hC, _, _⟩ := ht.nil_inv_cif
    have hvw_split := validWires_perm hperm.symm hvw
    have hvw₁ : ValidWires n Δ₁ :=
      ⟨(List.nodup_append.mp hvw_split.1).1, fun q hq => hvw_split.2 q (List.mem_append_left _ hq)⟩
    rcases ihC hvw₁ hC with hvC | ⟨E, R, rfl, hr⟩
    · obtain ⟨b, rfl⟩ := canonical_bit hvC hC
      right; exact ⟨.hole, .cif (.bconst b) M₁ M₂, rfl, .cif b M₁ M₂⟩
    · right; exact ⟨.cif E M₁ M₂, R, rfl, hr⟩
  | meas M ihM =>
    intro A hvw ht
    obtain ⟨rfl, hM⟩ := ht.nil_inv_meas
    rcases ihM hvw hM with hvM | ⟨E, R, rfl, hr⟩
    · obtain ⟨q, hq, rfl⟩ := canonical_Q hvM hM
      right; exact ⟨.hole, .meas (.wire q), rfl, .meas q hq⟩
    · right; exact ⟨.meas E, R, rfl, hr⟩

theorem isVal_of_wireList? {V : RTerm} {ws : List Nat} (h : wireList? V = some ws) : IsVal V := by
  rw [← wireTuple_of_wireList? h]
  exact isVal_wireTuple ws

/-- **Uniqueness of evaluation-context decomposition**. -/
theorem qc_decompose_unique {n₁ n₂ : Nat} : ∀ {E₁ E₂ : EvalCtx} {R₁ R₂ : RTerm},
    IsRedex n₁ R₁ → IsRedex n₂ R₂ → E₁.plug R₁ = E₂.plug R₂ → E₁ = E₂ ∧ R₁ = R₂ := by
  intro E₁
  induction E₁ with
  | hole =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole => exact ⟨rfl, heq⟩
    | appL E₂ N =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ with
      | beta => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.lam _ _))
      | whileUnfold => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.whileVal _ _))
      | gateApp => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.gateVal _ _))
      | _ => cases heq
    | appR V hV E₂ =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ with
      | beta _ _ _ hV₁ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₂ (h2 ▸ hV₁))
      | whileUnfold _ _ _ hV₁ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₂ (h2 ▸ hV₁))
      | gateApp _ _ _ _ hws _ _ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₂ (h2 ▸ isVal_of_wireList? hws))
      | _ => cases heq
    | pairL E₂ N =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ <;> cases heq
    | pairR V hV E₂ =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ <;> cases heq
    | letUnit E₂ N =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ <;> try cases heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.unit))
    | letPair E₂ N =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ with
      | letPair _ _ _ hv₁ hv₂ =>
        injection heq with h1 _
        exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.pair hv₁ hv₂))
      | _ => cases heq
    | cif E₂ M₁ M₂ =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ <;> try cases heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.bconst _))
    | meas E₂ =>
      simp only [EvalCtx.plug] at heq
      cases hr₁ <;> try cases heq
      injection heq with h1
      exact False.elim (isVal_plug_eq hr₂ (h1 ▸ IsVal.wire _))
  | appL E₁ N ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ with
      | beta => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.lam _ _))
      | whileUnfold => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.whileVal _ _))
      | gateApp => injection heq with h1 _; exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.gateVal _ _))
      | _ => cases heq
    | appL E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | appR V hV E₂ =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₁ (h1 ▸ hV))
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | appR V hV E₁ ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ with
      | beta _ _ _ hV₂ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₁ (h2 ▸ hV₂))
      | whileUnfold _ _ _ hV₂ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₁ (h2 ▸ hV₂))
      | gateApp _ _ _ _ hws _ _ =>
        injection heq with _ h2
        exact False.elim (isVal_plug_eq hr₁ (h2 ▸ isVal_of_wireList? hws))
      | _ => cases heq
    | appL E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₂ (h1.symm ▸ hV))
    | appR V' hV' E₂ =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h1
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h2
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | pairL E₁ N ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ <;> cases heq
    | pairL E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | pairR V hV E₂ =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₁ (h1 ▸ hV))
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | pairR V hV E₁ ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ <;> cases heq
    | pairL E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₂ (h1.symm ▸ hV))
    | pairR V' hV' E₂ =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h1
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h2
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | letUnit E₁ N ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ <;> try cases heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.unit))
    | letUnit E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | letPair E₁ N ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ with
      | letPair _ _ _ hv₁ hv₂ =>
        injection heq with h1 _
        exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.pair hv₁ hv₂))
      | _ => cases heq
    | letPair E₂ N' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2
      subst h2
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | cif E₁ M₁ M₂ ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ <;> try cases heq
      injection heq with h1 _
      exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.bconst _))
    | cif E₂ M₁' M₂' =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1 h2 h3
      subst h2; subst h3
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq
  | meas E₁ ih =>
    intro E₂ R₁ R₂ hr₁ hr₂ heq
    cases E₂ with
    | hole =>
      simp only [EvalCtx.plug] at heq
      cases hr₂ <;> try cases heq
      injection heq with h1
      exact False.elim (isVal_plug_eq hr₁ (h1 ▸ IsVal.wire _))
    | meas E₂ =>
      simp only [EvalCtx.plug] at heq
      injection heq with h1
      obtain ⟨rfl, rfl⟩ := ih hr₁ hr₂ h1
      exact ⟨rfl, rfl⟩
    | _ => simp only [EvalCtx.plug] at heq; cases heq

@[reducible] private def qcStepInvSpec {K : Type} [Scalar K] [GateInterp K]
    (n : Nat) (ρ : Mat K (qs n) (qs n)) (E : EvalCtx) (lbl : QCLabel) (cfg' : QCConfig K) :
    RTerm → Prop
  | .app (.lam _ M₀) V => lbl = .det ∧ cfg' = ⟨n, ρ, E.plug (M₀.subst0 V)⟩
  | .letUnit .unit N => lbl = .det ∧ cfg' = ⟨n, ρ, E.plug N⟩
  | .letPair (.pair V₁ V₂) N => lbl = .det ∧ cfg' = ⟨n, ρ, E.plug (N.substPair V₁ V₂)⟩
  | .cif (.bconst true) M₁ _ => lbl = .det ∧ cfg' = ⟨n, ρ, E.plug M₁⟩
  | .cif (.bconst false) _ M₂ => lbl = .det ∧ cfg' = ⟨n, ρ, E.plug M₂⟩
  | .app (.whileVal X S) V =>
      lbl = .loop ∧
      cfg' = ⟨n, ρ, E.plug (.letPair (S.subst0 V) (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1)))⟩
  | .ket b => lbl = .det ∧ cfg' = ⟨n + 1, allocState K n b ρ, E.plug (.wire n)⟩
  | .app (.gateVal k c) V =>
      ∃ (ws : List Nat), ∃ (_hws : wireList? V = some ws), ∃ (hlen : ws.length = k), ValidWires n ws ∧
        lbl = .det ∧
        cfg' = ⟨n, liftOnWires n ws (hlen ▸ (Circ.toCircuit c).denote) ⬝ ρ ⬝
                    (liftOnWires n ws (hlen ▸ (Circ.toCircuit c).denote))†, E.plug V⟩
  | .meas (.wire q) =>
      ∃ b : Bool, lbl = .meas b ∧
        cfg' = ⟨n, measBranch K n q (if b then 1 else 0) ρ, E.plug (.bconst b)⟩
  | _ => False

private theorem qcStep_eq_inv_aux {K : Type} [Scalar K] [GateInterp K]
    {lbl : QCLabel} {n : Nat} {ρ : Mat K (qs n) (qs n)} {M : RTerm} {cfg' : QCConfig K}
    (hs : QCStep K lbl ⟨n, ρ, M⟩ cfg') :
    ∀ {E : EvalCtx} {R : RTerm},
      IsRedex n R → M = E.plug R → qcStepInvSpec n ρ E lbl cfg' R := by
  cases hs with
  | beta E' A' M' V' hV' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.beta (n := n) A' M' V' hV') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | letUnit E' N' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.letUnit (n := n) N') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | letPair E' V₁' V₂' N' h₁' h₂' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.letPair (n := n) V₁' V₂' N' h₁' h₂') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | ifTrue E' M₁' M₂' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.cif (n := n) true M₁' M₂') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | ifFalse E' M₁' M₂' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.cif (n := n) false M₁' M₂') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | whileUnfold E' X' S' V' hV' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.whileUnfold (n := n) X' S' V' hV') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | allocKet E' b' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.ket (n := n) b') hr heq
    cases hR; exact ⟨rfl, rfl⟩
  | applyUnitary E' k' c' V' ws' hws' hlen' hvw' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.gateApp k' c' V' ws' hws' hlen' hvw') hr heq
    cases hR; exact ⟨ws', hws', hlen', hvw', rfl, rfl⟩
  | meas E' q' hq' b' =>
    intro E R hr heq
    obtain ⟨rfl, hR⟩ := qc_decompose_unique (.meas q' hq') hr heq
    cases hR; exact ⟨b', rfl, rfl⟩

private theorem qcStep_eq_inv {K : Type} [Scalar K] [GateInterp K]
    {n : Nat} {ρ : Mat K (qs n) (qs n)} {E : EvalCtx} {R : RTerm} (hr : IsRedex n R)
    {lbl : QCLabel} {cfg' : QCConfig K}
    (hs : QCStep K lbl ⟨n, ρ, E.plug R⟩ cfg') :
    qcStepInvSpec n ρ E lbl cfg' R :=
  qcStep_eq_inv_aux hs hr rfl

/-- **Determinism** for `.det`, `.loop`, and fixed-outcome `.meas b` steps. -/
theorem qcStep_deterministic {K : Type} [Scalar K] [GateInterp K]
    {lbl : QCLabel} {cfg cfg₁ cfg₂ : QCConfig K}
    (h₁ : QCStep K lbl cfg cfg₁) (h₂ : QCStep K lbl cfg cfg₂) : cfg₁ = cfg₂ := by
  cases h₁ with
  | beta E A' M' V hV =>
    have inv := qcStep_eq_inv (.beta A' M' V hV) h₂
    exact inv.2.symm
  | letUnit E N =>
    have inv := qcStep_eq_inv (.letUnit N) h₂
    exact inv.2.symm
  | letPair E V₁ V₂ N h₁' h₂' =>
    have inv := qcStep_eq_inv (.letPair V₁ V₂ N h₁' h₂') h₂
    exact inv.2.symm
  | ifTrue E M₁ M₂ =>
    have inv := qcStep_eq_inv (.cif true M₁ M₂) h₂
    exact inv.2.symm
  | ifFalse E M₁ M₂ =>
    have inv := qcStep_eq_inv (.cif false M₁ M₂) h₂
    exact inv.2.symm
  | whileUnfold E X S V hV =>
    have inv := qcStep_eq_inv (.whileUnfold X S V hV) h₂
    exact inv.2.symm
  | allocKet E b =>
    have inv := qcStep_eq_inv (.ket b) h₂
    exact inv.2.symm
  | applyUnitary E k c V ws hws hlen hvw =>
    obtain ⟨ws₂, hws₂, hlen₂, hvw₂, _, heq⟩ := qcStep_eq_inv (.gateApp k c V ws hws hlen hvw) h₂
    have hws_eq : ws = ws₂ := by rw [hws] at hws₂; exact Option.some.inj hws₂
    subst hws_eq
    exact heq.symm
  | meas E q hq b =>
    obtain ⟨b₂, hlbl, heq⟩ := qcStep_eq_inv (.meas q hq) h₂
    cases hlbl
    exact heq.symm

/-- **Progress & unique decomposition (`qc_progress`)**:
every well-typed closed configuration `⟨n, ρ, M⟩` is either a value (`IsVal M`),
takes a unique deterministic (`.det`) or loop (`.loop`) step preserving well-formedness,
or is at a `meas (wire q)` redex with both outcome branches preserving well-formedness and
satisfying `Tr(ρ₀) + Tr(ρ₁) = Tr(ρ)`. -/
theorem qc_progress {K : Type} [Scalar K] [GateInterp K]
    {cfg : QCConfig K} {Δ : List Nat} {A : Ty} (hwf : cfg.WF Δ A) :
    IsVal cfg.term ∨
    (∃ lbl cfg' Δ', (lbl = .det ∨ lbl = .loop) ∧ QCStep K lbl cfg cfg' ∧ cfg'.WF Δ' A ∧
      ∀ lbl' cfg'', QCStep K lbl' cfg cfg'' → lbl' = lbl ∧ cfg'' = cfg') ∨
    (∃ (E : EvalCtx) (q : Nat) (Δ' : List Nat), cfg.term = E.plug (.meas (.wire q)) ∧ q < cfg.n ∧
      (let cfg₀ : QCConfig K := ⟨cfg.n, measBranch K cfg.n q 0 cfg.state, E.plug (.bconst false)⟩
       let cfg₁ : QCConfig K := ⟨cfg.n, measBranch K cfg.n q 1 cfg.state, E.plug (.bconst true)⟩
       QCStep K (.meas false) cfg cfg₀ ∧ QCStep K (.meas true) cfg cfg₁ ∧
       cfg₀.WF Δ' A ∧ cfg₁.WF Δ' A ∧
       Mat.trace cfg₀.state + Mat.trace cfg₁.state = Mat.trace cfg.state)) := by
  rcases cfg with ⟨n, ρ, M⟩
  rcases qc_decompose_exists hwf.1 hwf.2 with hv | ⟨E, R, rfl, hr⟩
  · exact Or.inl hv
  · right
    cases hr with
    | beta B body V hV =>
      left
      have hs : QCStep K .det ⟨n, ρ, E.plug (.app (.lam B body) V)⟩ ⟨n, ρ, E.plug (body.subst0 V)⟩ :=
        .beta E B body V hV
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.beta B body V hV) hs'
      exact ⟨rfl, rfl⟩
    | letUnit N =>
      left
      have hs : QCStep K .det ⟨n, ρ, E.plug (.letUnit .unit N)⟩ ⟨n, ρ, E.plug N⟩ := .letUnit E N
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.letUnit N) hs'
      exact ⟨rfl, rfl⟩
    | letPair V₁ V₂ N h₁ h₂ =>
      left
      have hs : QCStep K .det ⟨n, ρ, E.plug (.letPair (.pair V₁ V₂) N)⟩ ⟨n, ρ, E.plug (N.substPair V₁ V₂)⟩ :=
        .letPair E V₁ V₂ N h₁ h₂
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.letPair V₁ V₂ N h₁ h₂) hs'
      exact ⟨rfl, rfl⟩
    | cif b M₁ M₂ =>
      left
      cases b
      · have hs : QCStep K .det ⟨n, ρ, E.plug (.cif (.bconst false) M₁ M₂)⟩ ⟨n, ρ, E.plug M₂⟩ :=
          .ifFalse E M₁ M₂
        obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
        refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
        obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.cif false M₁ M₂) hs'
        exact ⟨rfl, rfl⟩
      · have hs : QCStep K .det ⟨n, ρ, E.plug (.cif (.bconst true) M₁ M₂)⟩ ⟨n, ρ, E.plug M₁⟩ :=
          .ifTrue E M₁ M₂
        obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
        refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
        obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.cif true M₁ M₂) hs'
        exact ⟨rfl, rfl⟩
    | whileUnfold X S V hV =>
      left
      have hs : QCStep K .loop ⟨n, ρ, E.plug (.app (.whileVal X S) V)⟩ _ :=
        .whileUnfold E X S V hV
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.loop, _, Δ', Or.inr rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.whileUnfold X S V hV) hs'
      exact ⟨rfl, rfl⟩
    | ket b =>
      left
      have hs : QCStep K .det ⟨n, ρ, E.plug (.ket b)⟩ ⟨n + 1, allocState K n b ρ, E.plug (.wire n)⟩ :=
        .allocKet E b
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨rfl, rfl⟩ := qcStep_eq_inv (.ket b) hs'
      exact ⟨rfl, rfl⟩
    | gateApp k c V ws hws hlen hvw =>
      left
      have hs : QCStep K .det ⟨n, ρ, E.plug (.app (.gateVal k c) V)⟩ _ :=
        .applyUnitary E k c V ws hws hlen hvw
      obtain ⟨Δ', hwf'⟩ := qc_subject_reduction hwf hs
      refine ⟨.det, _, Δ', Or.inl rfl, hs, hwf', fun lbl' cfg'' hs' => ?_⟩
      obtain ⟨ws', hws', hlen', hvw', rfl, rfl⟩ := qcStep_eq_inv (.gateApp k c V ws hws hlen hvw) hs'
      have hws_eq : ws = ws' := by rw [hws] at hws'; exact Option.some.inj hws'
      subst hws_eq
      exact ⟨rfl, rfl⟩
    | meas q hq =>
      right
      have hs0 : QCStep K (.meas false) ⟨n, ρ, E.plug (.meas (.wire q))⟩
          ⟨n, measBranch K n q 0 ρ, E.plug (.bconst false)⟩ := .meas E q hq false
      have hs1 : QCStep K (.meas true) ⟨n, ρ, E.plug (.meas (.wire q))⟩
          ⟨n, measBranch K n q 1 ρ, E.plug (.bconst true)⟩ := .meas E q hq true
      obtain ⟨Δ₁, Δ₂, C, _, _, _, _, hR, hrep⟩ := E.replace_typing hwf.1 hwf.2
      obtain ⟨rfl, _⟩ := hR.nil_inv_meas
      have hwf0 := hrep (Nat.le_refl _) ⟨.nil, fun _ h => by simp at h⟩
        (fun _ h => by simp at h) (.bconst (b := false) trivial)
      have hwf1 := hrep (Nat.le_refl _) ⟨.nil, fun _ h => by simp at h⟩
        (fun _ h => by simp at h) (.bconst (b := true) trivial)
      exact ⟨E, q, [] ++ Δ₂, rfl, hq, hs0, hs1, hwf0, hwf1, trace_measBranch_sum n q ρ⟩

end Progress

/-! ## Graded operational–denotational adequacy (`qc_graded_adequacy`) -/

section GradedAdequacy

open scoped While.SuperOp

/-- Decidable Boolean check for `List.Nodup` on `Nat`. -/
def nodupBool : List Nat → Bool
  | [] => true
  | x :: xs => !xs.contains x && nodupBool xs

theorem nodupBool_eq_true_iff : ∀ {xs : List Nat}, nodupBool xs = true ↔ xs.Nodup
  | [] => by simp [nodupBool]
  | x :: xs => by
    simp only [nodupBool, Bool.and_eq_true, Bool.not_eq_true', List.nodup_cons]
    have hmem : xs.contains x = false ↔ x ∉ xs := by simp
    rw [hmem, nodupBool_eq_true_iff]

/-- Computable check matching `ValidWires n ws`. -/
def validWiresBool (n : Nat) (ws : List Nat) : Bool :=
  nodupBool ws && ws.all (fun q => decide (q < n))

theorem validWiresBool_eq_true_iff {n : Nat} {ws : List Nat} :
    validWiresBool n ws = true ↔ ValidWires n ws := by
  simp only [validWiresBool, Bool.and_eq_true, nodupBool_eq_true_iff, List.all_eq_true,
    decide_eq_true_eq]
  rfl

instance (n : Nat) (ws : List Nat) : Decidable (ValidWires n ws) :=
  decidable_of_iff (validWiresBool n ws = true) validWiresBool_eq_true_iff

/-- Computable left-to-right call-by-value evaluation-context decomposition. -/
def decompose? (n : Nat) : RTerm → Option (EvalCtx × RTerm)
  | .var _ | .wire _ | .unit | .bconst _ | .lam .. | .whileVal .. | .gateVal .. => none
  | .ket b => some (.hole, .ket b)
  | .pair M N =>
    if hM : IsVal M then
      match decompose? n N with
      | some (E, R) => some (.pairR M hM E, R)
      | none => none
    else
      match decompose? n M with
      | some (E, R) => some (.pairL E N, R)
      | none => none
  | .app M N =>
    if hM : IsVal M then
      if _ : IsVal N then
        match M with
        | .lam _ _ | .whileVal .. => some (.hole, .app M N)
        | .gateVal k _ =>
          match wireList? N with
          | some ws => if _ : ws.length = k ∧ ValidWires n ws then some (.hole, .app M N) else none
          | none => none
        | _ => none
      else
        match decompose? n N with
        | some (E, R) => some (.appR M hM E, R)
        | none => none
    else
      match decompose? n M with
      | some (E, R) => some (.appL E N, R)
      | none => none
  | .letUnit M N =>
    if _ : IsVal M then
      match M with
      | .unit => some (.hole, .letUnit .unit N)
      | _ => none
    else
      match decompose? n M with
      | some (E, R) => some (.letUnit E N, R)
      | none => none
  | .letPair M N =>
    if _ : IsVal M then
      match M with
      | .pair _ _ => some (.hole, .letPair M N)
      | _ => none
    else
      match decompose? n M with
      | some (E, R) => some (.letPair E N, R)
      | none => none
  | .cif C M₁ M₂ =>
    if _ : IsVal C then
      match C with
      | .bconst _ => some (.hole, .cif C M₁ M₂)
      | _ => none
    else
      match decompose? n C with
      | some (E, R) => some (.cif E M₁ M₂, R)
      | none => none
  | .meas M =>
    if _ : IsVal M then
      match M with
      | .wire q => if _ : q < n then some (.hole, .meas (.wire q)) else none
      | _ => none
    else
      match decompose? n M with
      | some (E, R) => some (.meas E, R)
      | none => none

theorem decompose?_plug {n : Nat} {E : EvalCtx} {R : RTerm} (hr : IsRedex n R) :
    decompose? n (E.plug R) = some (E, R) := by
  induction E with
  | hole =>
    cases hr with
    | beta A M _ hV => simp [EvalCtx.plug, decompose?, IsVal.lam A M, hV]
    | letUnit _ => simp [EvalCtx.plug, decompose?, IsVal.unit]
    | letPair _ _ _ h₁ h₂ => simp [EvalCtx.plug, decompose?, IsVal.pair h₁ h₂]
    | cif b _ _ => simp [EvalCtx.plug, decompose?, IsVal.bconst b]
    | whileUnfold X S _ hV => simp [EvalCtx.plug, decompose?, IsVal.whileVal X S, hV]
    | ket b => simp [EvalCtx.plug, decompose?]
    | gateApp k c V ws hws hlen hvw =>
      have hv := isVal_of_wireList? hws
      simp [EvalCtx.plug, decompose?, IsVal.gateVal k c, hv, hws, hlen, hvw]
    | meas q hq => simp [EvalCtx.plug, decompose?, IsVal.wire q, hq]
  | appL E N ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]
  | appR V hV E ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hV, hnv, ih]
  | pairL E N ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]
  | pairR V hV E ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hV, ih]
  | letUnit E N ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]
  | letPair E N ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]
  | cif E M₁ M₂ ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]
  | meas E ih =>
    have hnv : ¬ IsVal (E.plug R) := isVal_plug_eq hr
    simp [EvalCtx.plug, decompose?, hnv, ih]

/-- Bounded-fuel, bounded-loop-step operational evaluator for `QCStep`: returns the sum of
the reduced density matrices on `w` output wires over all measurement paths that terminate in
`≤ fuel` total steps and `≤ loopBudget` `whileUnfold` steps. -/
def evalQC (K : Type) [Scalar K] [GateInterp K] (w : Nat) :
    Nat → Nat → (n : Nat) → Mat K (qs n) (qs n) → RTerm → Mat K (qs w) (qs w)
  | 0, _, _, _, _ => Mat.zero
  | fuel + 1, loopBudget, n, ρ, M =>
    if _ : IsVal M then
      match wireList? M with
      | some ws => if h : ws.length = w then h ▸ extractWires n ws ρ else Mat.zero
      | none => Mat.zero
    else
      match decompose? n M with
      | some (E, .app (.lam _ body) V) =>
        evalQC K w fuel loopBudget n ρ (E.plug (body.subst0 V))
      | some (E, .letUnit .unit N) =>
        evalQC K w fuel loopBudget n ρ (E.plug N)
      | some (E, .letPair (.pair V₁ V₂) N) =>
        evalQC K w fuel loopBudget n ρ (E.plug (N.substPair V₁ V₂))
      | some (E, .cif (.bconst b) M₁ M₂) =>
        evalQC K w fuel loopBudget n ρ (E.plug (if b then M₁ else M₂))
      | some (E, .app (.whileVal X S) V) =>
        match loopBudget with
        | 0 => Mat.zero
        | b + 1 =>
          evalQC K w fuel b n ρ
            (E.plug (.letPair (S.subst0 V) (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1))))
      | some (E, .ket b) =>
        evalQC K w fuel loopBudget (n + 1) (allocState K n b ρ) (E.plug (.wire n))
      | some (E, .app (.gateVal k c) V) =>
        match wireList? V with
        | some ws =>
          if hlen : ws.length = k then
            let U := liftOnWires n ws (hlen ▸ (Circ.toCircuit c).denote)
            evalQC K w fuel loopBudget n (U ⬝ ρ ⬝ U†) (E.plug V)
          else Mat.zero
        | none => Mat.zero
      | some (E, .meas (.wire q)) =>
        evalQC K w fuel loopBudget n (measBranch K n q 0 ρ) (E.plug (.bconst false)) +
        evalQC K w fuel loopBudget n (measBranch K n q 1 ρ) (E.plug (.bconst true))
      | _ => Mat.zero

theorem evalQC_val_wireTuple {K : Type} [Scalar K] [GateInterp K] {w fuel b n : Nat}
    (ρ : Mat K (qs n) (qs n)) {ws : List Nat} (hw : ws.length = w) :
    evalQC K w (fuel + 1) b n ρ (wireTuple ws) = hw ▸ extractWires n ws ρ := by
  simp [evalQC, isVal_wireTuple, wireList?_wireTuple, hw]

theorem evalQC_detStep {K : Type} [Scalar K] [GateInterp K] {w fuel b n n' : Nat}
    {ρ : Mat K (qs n) (qs n)} {ρ' : Mat K (qs n') (qs n')} {M M' : RTerm}
    (hs : QCStep K .det ⟨n, ρ, M⟩ ⟨n', ρ', M'⟩) :
    evalQC K w (fuel + 1) b n ρ M = evalQC K w fuel b n' ρ' M' := by
  cases hs with
  | beta E A body V hV =>
    have hr := IsRedex.beta (n := n) A body V hV
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | letUnit E N =>
    have hr := IsRedex.letUnit (n := n) N
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | letPair E V₁ V₂ N h₁ h₂ =>
    have hr := IsRedex.letPair (n := n) V₁ V₂ N h₁ h₂
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | ifTrue E M₁ M₂ =>
    have hr := IsRedex.cif (n := n) true M₁ M₂
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | ifFalse E M₁ M₂ =>
    have hr := IsRedex.cif (n := n) false M₁ M₂
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | allocKet E b' =>
    have hr := IsRedex.ket (n := n) b'
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]
  | applyUnitary E k c V ws hws hlen hvw =>
    have hr := IsRedex.gateApp (n := n) k c V ws hws hlen hvw
    simp [evalQC, isVal_plug_eq hr, decompose?_plug hr, hws, hlen]

theorem evalQC_whileZero {K : Type} [Scalar K] [GateInterp K] {w fuel n : Nat}
    (ρ : Mat K (qs n) (qs n)) (E : EvalCtx) (X : Ty) (S V : RTerm) (hV : IsVal V) :
    evalQC K w (fuel + 1) 0 n ρ (E.plug (.app (.whileVal X S) V)) = Mat.zero := by
  have hr := IsRedex.whileUnfold (n := n) X S V hV
  simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]

theorem evalQC_whileSucc {K : Type} [Scalar K] [GateInterp K] {w fuel b n : Nat}
    (ρ : Mat K (qs n) (qs n)) (E : EvalCtx) (X : Ty) (S V : RTerm) (hV : IsVal V) :
    evalQC K w (fuel + 1) (b + 1) n ρ (E.plug (.app (.whileVal X S) V)) =
      evalQC K w fuel b n ρ
        (E.plug (.letPair (S.subst0 V) (.cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1)))) := by
  have hr := IsRedex.whileUnfold (n := n) X S V hV
  simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]

theorem evalQC_measStep {K : Type} [Scalar K] [GateInterp K] {w fuel b n : Nat}
    (ρ : Mat K (qs n) (qs n)) (E : EvalCtx) (q : Nat) (hq : q < n) :
    evalQC K w (fuel + 1) b n ρ (E.plug (.meas (.wire q))) =
      evalQC K w fuel b n (measBranch K n q 0 ρ) (E.plug (.bconst false)) +
      evalQC K w fuel b n (measBranch K n q 1 ρ) (E.plug (.bconst true)) := by
  have hr := IsRedex.meas (n := n) q hq
  simp [evalQC, isVal_plug_eq hr, decompose?_plug hr]

theorem qcStep_det_plug {K : Type} [Scalar K] [GateInterp K] {n n' : Nat}
    {ρ : Mat K (qs n) (qs n)} {ρ' : Mat K (qs n') (qs n')} {M M' : RTerm}
    (E : EvalCtx) (hs : QCStep K .det ⟨n, ρ, M⟩ ⟨n', ρ', M'⟩) :
    QCStep K .det ⟨n, ρ, E.plug M⟩ ⟨n', ρ', E.plug M'⟩ := by
  cases hs with
  | beta E₀ A body V hV =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .beta (E.comp E₀) A body V hV
  | letUnit E₀ N =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .letUnit (E.comp E₀) N
  | letPair E₀ V₁ V₂ N h₁ h₂ =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .letPair (E.comp E₀) V₁ V₂ N h₁ h₂
  | ifTrue E₀ M₁ M₂ =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .ifTrue (E.comp E₀) M₁ M₂
  | ifFalse E₀ M₁ M₂ =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .ifFalse (E.comp E₀) M₁ M₂
  | allocKet E₀ b =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .allocKet (E.comp E₀) b
  | applyUnitary E₀ k c V ws hws hlen hvw =>
    rw [← EvalCtx.plug_comp, ← EvalCtx.plug_comp]
    exact .applyUnitary (E.comp E₀) k c V ws hws hlen hvw

/-- Finite non-loop operational evaluation tree reaching output configuration list `outs`
in at most `f` total `.det`/`.meas` steps. -/
inductive NoLoopRun (K : Type) [Scalar K] [GateInterp K] :
    Nat → (n : Nat) → Mat K (qs n) (qs n) → RTerm →
    List (Σ m, Mat K (qs m) (qs m) × RTerm) → Prop where
  | val {f n : Nat} {ρ : Mat K (qs n) (qs n)} {V : RTerm} :
      IsVal V → NoLoopRun K f n ρ V [⟨n, ρ, V⟩]
  | det {f n n' : Nat} {ρ : Mat K (qs n) (qs n)} {ρ' : Mat K (qs n') (qs n')}
      {M M' : RTerm} {outs} :
      QCStep K .det ⟨n, ρ, M⟩ ⟨n', ρ', M'⟩ →
      NoLoopRun K f n' ρ' M' outs →
      NoLoopRun K (f + 1) n ρ M outs
  | meas {f n : Nat} {ρ : Mat K (qs n) (qs n)} (E : EvalCtx) (q : Nat) (hq : q < n)
      {outs₀ outs₁} :
      NoLoopRun K f n (measBranch K n q 0 ρ) (E.plug (.bconst false)) outs₀ →
      NoLoopRun K f n (measBranch K n q 1 ρ) (E.plug (.bconst true)) outs₁ →
      NoLoopRun K (f + 1) n ρ (E.plug (.meas (.wire q))) (outs₀ ++ outs₁)

theorem wireTuple_shift (c : Nat) : (ws : List Nat) → (wireTuple ws).shift c = wireTuple ws
  | [] => rfl
  | [_] => rfl
  | _ :: q' :: qs => by simp [wireTuple, RTerm.shift, wireTuple_shift c (q' :: qs)]

private theorem foldl_add_init {K : Type} [Scalar K] {α : Type} {xs : Ports}
    (g : α → Mat K xs xs) (l : List α) (init : Mat K xs xs) :
    l.foldl (fun acc x => acc + g x) init = init + l.foldl (fun acc x => acc + g x) Mat.zero := by
  induction l generalizing init with
  | nil => simp [Mat.add_zero]
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [ih (init + g a), ih (Mat.zero + g a), Mat.zero_add, Mat.add_assoc]

theorem evalQC_of_noLoopRun_plug {K : Type} [Scalar K] [GateInterp K]
    (w b : Nat) (E : EvalCtx)
    (evalCont : (m : Nat) → Mat K (qs m) (qs m) → RTerm → Mat K (qs w) (qs w))
    (G : Nat) :
    ∀ {f n ρ M outs}, NoLoopRun K f n ρ M outs →
      (∀ e ∈ outs, ∀ F, G ≤ F → evalQC K w F b e.1 e.2.1 (E.plug e.2.2) = evalCont e.1 e.2.1 e.2.2) →
      ∀ F, f + G ≤ F →
        evalQC K w F b n ρ (E.plug M) =
          outs.foldl (fun acc e => acc + evalCont e.1 e.2.1 e.2.2) Mat.zero := by
  intro f n ρ M outs hrun
  induction hrun with
  | @val f₀ n₀ ρ₀ V hV =>
    intro hbase F hF
    have hFG : G ≤ F := Nat.le_trans (Nat.le_add_left G f₀) hF
    simpa [Mat.zero_add] using hbase ⟨n₀, ρ₀, V⟩ (List.mem_singleton.mpr rfl) F hFG
  | @det f₀ n₀ n₁ ρ₀ ρ₁ M₀ M₁ outs₀ hs hrest ih =>
    intro hbase F hF
    cases F with
    | zero => omega
    | succ F' =>
      rw [evalQC_detStep (qcStep_det_plug E hs)]
      exact ih hbase F' (by omega)
  | @meas f₀ n₀ ρ₀ E₀ q hq outs₀ outs₁ h₀ h₁ ih₀ ih₁ =>
    intro hbase F hF
    cases F with
    | zero => omega
    | succ F' =>
      rw [← EvalCtx.plug_comp, evalQC_measStep _ (E.comp E₀) q hq, EvalCtx.plug_comp, EvalCtx.plug_comp]
      have hb0 : ∀ e ∈ outs₀, ∀ F₁, G ≤ F₁ →
          evalQC K w F₁ b e.1 e.2.1 (E.plug e.2.2) = evalCont e.1 e.2.1 e.2.2 :=
        fun e he => hbase e (List.mem_append_left _ he)
      have hb1 : ∀ e ∈ outs₁, ∀ F₁, G ≤ F₁ →
          evalQC K w F₁ b e.1 e.2.1 (E.plug e.2.2) = evalCont e.1 e.2.1 e.2.2 :=
        fun e he => hbase e (List.mem_append_right _ he)
      rw [ih₀ hb0 F' (by omega), ih₁ hb1 F' (by omega), List.foldl_append]
      exact (foldl_add_init (fun e => evalCont e.1 e.2.1 e.2.2) outs₁ _).symm

/-- Entry of a loop-body outcome list: `(continue?, ⟨m, σ, ws⟩)`. -/
abbrev LoopOutEntry (K : Type) := Bool × (Σ m : Nat, Mat K (qs m) (qs m) × List Nat)

/-- Embed a loop-body outcome entry as a runtime pair `(.bconst tag, wireTuple ws)`. -/
def LoopOutEntry.toConfig {K : Type} :
    LoopOutEntry K → Σ m : Nat, Mat K (qs m) (qs m) × RTerm
  | (tag, ⟨m, σ, ws⟩) => ⟨m, σ, .pair (.bconst tag) (wireTuple ws)⟩

/-- Sum the reduced `w`-qubit density matrices for all entries matching `tag`. -/
def sumTag {K : Type} [Scalar K] (w : Nat) (tag : Bool) : List (LoopOutEntry K) → Mat K (qs w) (qs w)
  | [] => Mat.zero
  | (b, ⟨m, σ, ws⟩) :: rest =>
    (if b == tag then
      if h : ws.length = w then h ▸ extractWires m ws σ else Mat.zero
    else Mat.zero) + sumTag w tag rest

theorem foldl_split_exit_cont {K : Type} [Scalar K] (w : Nat)
    (G : While.SuperOp K (qs w) (qs w)) (outs : List (LoopOutEntry K))
    (hlen : ∀ e ∈ outs, e.2.2.2.length = w) :
    outs.foldl (fun acc e => acc +
      if e.1 then
        if h : e.2.2.2.length = w then G.apply (h ▸ extractWires e.2.1 e.2.2.2 e.2.2.1) else Mat.zero
      else
        if h : e.2.2.2.length = w then h ▸ extractWires e.2.1 e.2.2.2 e.2.2.1 else Mat.zero)
      Mat.zero =
      sumTag w false outs + G.apply (sumTag w true outs) := by
  induction outs with
  | nil => simp [sumTag, G.map_zero, Mat.add_zero]
  | cons hd tl ih =>
    rcases hd with ⟨b, ⟨m, σ, ws⟩⟩
    have hm : ws.length = w := hlen _ List.mem_cons_self
    have ih' := ih (fun e he => hlen e (List.mem_cons_of_mem _ he))
    simp only [List.foldl_cons, Mat.zero_add]
    rw [foldl_add_init (l := tl) (init := _)]
    rw [ih']
    cases b with
    | false =>
      simp only [sumTag, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, hm, dite_true,
        beq_iff_eq, Mat.zero_add]
      rw [Mat.add_assoc]
    | true =>
      simp only [sumTag, ↓reduceIte, beq_self_eq_true, hm, dite_true,
        beq_iff_eq, Bool.true_eq_false, Mat.zero_add, G.map_add]
      rw [← Mat.add_assoc, Mat.add_comm (G.apply (hm ▸ extractWires m ws σ)) (sumTag w false tl),
        Mat.add_assoc]

/-- Operational CP specification for a first-order loop body `S` on `w`-qubit data:
`S` has at most one free variable `0`, and for any heap `n`, wires `ws` (`ws.length = w`),
and heap state `ρ`, `S[wireTuple ws/0]` reduces without unfolding loops in `≤ stepFuel` steps
to tagged wire tuples whose false outcomes sum to `B₀(ρ|_ws)` and whose true outcomes sum
to `D₀(ρ|_ws)`. -/
structure StepCPSpec (K : Type) [Scalar K] [GateInterp K] (w stepFuel : Nat)
    (B₀ D₀ : While.SuperOp K (qs w) (qs w)) (S : RTerm) : Prop where
  closed_subst : ∀ k V, 1 ≤ k → S.subst k V = S
  run : ∀ (n : Nat) (ws : List Nat) (hw : ws.length = w), ValidWires n ws →
    ∀ (ρ : Mat K (qs n) (qs n)),
      ∃ outs : List (LoopOutEntry K),
        NoLoopRun K stepFuel n ρ (S.subst0 (wireTuple ws)) (outs.map LoopOutEntry.toConfig) ∧
        (∀ e ∈ outs, e.2.2.2.length = w ∧ ValidWires e.2.1 e.2.2.2) ∧
        sumTag w false outs = B₀.apply (hw ▸ extractWires n ws ρ) ∧
        sumTag w true outs = D₀.apply (hw ▸ extractWires n ws ρ)

private theorem foldl_map_toConfig {K : Type} [Scalar K] (w : Nat)
    (g : (m : Nat) → Mat K (qs m) (qs m) → RTerm → Mat K (qs w) (qs w))
    (outs : List (LoopOutEntry K)) :
    (outs.map LoopOutEntry.toConfig).foldl (fun acc e => acc + g e.1 e.2.1 e.2.2) Mat.zero =
      outs.foldl (fun acc e => acc + g e.2.1 e.2.2.1 (.pair (.bconst e.1) (wireTuple e.2.2.2))) Mat.zero := by
  suffices h : ∀ init,
      (outs.map LoopOutEntry.toConfig).foldl (fun acc e => acc + g e.1 e.2.1 e.2.2) init =
        outs.foldl (fun acc e => acc + g e.2.1 e.2.2.1 (.pair (.bconst e.1) (wireTuple e.2.2.2))) init from
    h Mat.zero
  induction outs with
  | nil => intro init; rfl
  | cons e tl ih =>
    intro init
    rcases e with ⟨b, ⟨m, σ, ws⟩⟩
    simp only [List.map_cons, LoopOutEntry.toConfig, List.foldl_cons]
    exact ih _

/-- **Graded Operational–Denotational Adequacy (`qc_graded_adequacy`)**:
for any first-order `while(x. S)` loop whose body `S` satisfies `StepCPSpec K w stepFuel B₀ D₀ S`,
the bounded-`b`-unfolding operational evaluator `evalQC` on `⟨ρ, while(x. S) ws⟩` agrees
**exactly** with the graded CP semantics `Graded.returnLe (gConst B₀) (gConst D₀) b`. -/
theorem qc_graded_adequacy {K : Type} [Scalar K] [GateInterp K]
    {w stepFuel : Nat} {B₀ D₀ : While.SuperOp K (qs w) (qs w)} {X : Ty} {S : RTerm}
    (hspec : StepCPSpec K w stepFuel B₀ D₀ S) :
    ∀ (b F n : Nat) (ws : List Nat) (hw : ws.length = w), ValidWires n ws →
      ∀ (ρ : Mat K (qs n) (qs n)),
        (b + 1) * (stepFuel + 3) ≤ F →
        evalQC K w F b n ρ (.app (.whileVal X S) (wireTuple ws)) =
          (While.Graded.returnLe (While.Graded.gConst B₀) (While.Graded.gConst D₀) b).apply
            (hw ▸ extractWires n ws ρ) := by
  intro b
  induction b with
  | zero =>
    intro F n ws hw _ ρ hF
    have hF1 : 1 ≤ F := Nat.le_trans (Nat.le_add_left 1 (stepFuel + 2)) (by simpa using hF)
    obtain ⟨F', rfl⟩ := Nat.exists_eq_add_of_le' hF1
    change evalQC K w (F' + 1) 0 n ρ (EvalCtx.hole.plug (.app (.whileVal X S) (wireTuple ws))) = _
    rw [evalQC_whileZero ρ .hole X S (wireTuple ws) (isVal_wireTuple ws),
      While.Graded.returnLe_zero, While.SuperOp.zero_apply]
  | succ b ih =>
    intro F n ws hw hvw ρ hF
    have hF1 : 1 ≤ F :=
      Nat.le_trans (Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)) hF
    obtain ⟨F₁, rfl⟩ := Nat.exists_eq_add_of_le' hF1
    change evalQC K w (F₁ + 1) (b + 1) n ρ (EvalCtx.hole.plug (.app (.whileVal X S) (wireTuple ws))) = _
    rw [evalQC_whileSucc ρ .hole X S (wireTuple ws) (isVal_wireTuple ws)]
    obtain ⟨outs, hrun, houts, hB, hD⟩ := hspec.run n ws hw hvw ρ
    let Ncont : RTerm := .cif (.var 0) (.app (.whileVal X S) (.var 1)) (.var 1)
    let Eloop : EvalCtx := .letPair .hole Ncont
    let G : While.SuperOp K (qs w) (qs w) :=
      While.Graded.returnLe (While.Graded.gConst B₀) (While.Graded.gConst D₀) b
    let evalCont : (m : Nat) → Mat K (qs m) (qs m) → RTerm → Mat K (qs w) (qs w) :=
      fun m σ t =>
        match t with
        | .pair (.bconst true) V =>
          match wireList? V with
          | some ws' => if h : ws'.length = w then G.apply (h ▸ extractWires m ws' σ) else Mat.zero
          | none => Mat.zero
        | .pair (.bconst false) V =>
          match wireList? V with
          | some ws' => if h : ws'.length = w then h ▸ extractWires m ws' σ else Mat.zero
          | none => Mat.zero
        | _ => Mat.zero
    have hbase : ∀ e ∈ outs.map LoopOutEntry.toConfig, ∀ F',
        2 + (b + 1) * (stepFuel + 3) ≤ F' →
        evalQC K w F' b e.1 e.2.1 (Eloop.plug e.2.2) = evalCont e.1 e.2.1 e.2.2 := by
      intro e he F' hF'
      rcases List.mem_map.mp he with ⟨⟨tag, ⟨m, σ, ws'⟩⟩, hmem, rfl⟩
      simp only [LoopOutEntry.toConfig] at *
      obtain ⟨hm, hvw'⟩ := houts _ hmem
      have hF2 : 2 ≤ F' := Nat.le_trans (Nat.le_add_right 2 _) hF'
      obtain ⟨F₂, rfl⟩ := Nat.exists_eq_add_of_le' hF2
      have hstep1 : QCStep K .det
          ⟨m, σ, Eloop.plug (.pair (.bconst tag) (wireTuple ws'))⟩
          ⟨m, σ, Ncont.substPair (.bconst tag) (wireTuple ws')⟩ :=
        .letPair .hole (.bconst tag) (wireTuple ws') Ncont (.bconst tag) (isVal_wireTuple ws')
      have hsubN : Ncont.substPair (.bconst tag) (wireTuple ws') =
          .cif (.bconst tag) (.app (.whileVal X S) (wireTuple ws')) (wireTuple ws') := by
        simp [Ncont, RTerm.substPair, RTerm.subst, RTerm.shift,
          hspec.closed_subst 1 _ (Nat.le_refl _), wireTuple_shift 0 ws']
      rw [show F₂ + 2 = (F₂ + 1) + 1 by omega]
      change evalQC K w ((F₂ + 1) + 1) b m σ (Eloop.plug (.pair (.bconst tag) (wireTuple ws'))) = _
      rw [evalQC_detStep hstep1, hsubN]
      cases tag with
      | false =>
        have hstep2 : QCStep K .det
            ⟨m, σ, .cif (.bconst false) (.app (.whileVal X S) (wireTuple ws')) (wireTuple ws')⟩
            ⟨m, σ, wireTuple ws'⟩ :=
          .ifFalse .hole _ _
        have hprod_pos : 1 ≤ (b + 1) * (stepFuel + 3) :=
          Nat.mul_pos (Nat.succ_pos _) (Nat.succ_pos _)
        have hF₂_ge1 : 1 ≤ F₂ := by omega
        obtain ⟨F₃, rfl⟩ := Nat.exists_eq_add_of_le' hF₂_ge1
        rw [evalQC_detStep hstep2, evalQC_val_wireTuple σ hm]
        simp [evalCont, wireList?_wireTuple, hm]
      | true =>
        have hstep2 : QCStep K .det
            ⟨m, σ, .cif (.bconst true) (.app (.whileVal X S) (wireTuple ws')) (wireTuple ws')⟩
            ⟨m, σ, .app (.whileVal X S) (wireTuple ws')⟩ :=
          .ifTrue .hole _ _
        rw [evalQC_detStep hstep2, ih F₂ m ws' hm hvw' σ (by omega)]
        simp [evalCont, wireList?_wireTuple, hm, G]
    have hF₁_ge : stepFuel + (2 + (b + 1) * (stepFuel + 3)) ≤ F₁ := by
      rw [Nat.succ_mul] at hF; omega
    have heval := evalQC_of_noLoopRun_plug w b Eloop evalCont (2 + (b + 1) * (stepFuel + 3))
      hrun hbase F₁ hF₁_ge
    change evalQC K w F₁ b n ρ (Eloop.plug (S.subst0 (wireTuple ws))) = _
    rw [heval, foldl_map_toConfig]
    have heqEval :
        outs.foldl (fun acc e => acc + evalCont e.2.1 e.2.2.1 (.pair (.bconst e.1) (wireTuple e.2.2.2))) Mat.zero =
        outs.foldl (fun acc e => acc +
          if e.1 then
            if h : e.2.2.2.length = w then G.apply (h ▸ extractWires e.2.1 e.2.2.2 e.2.2.1) else Mat.zero
          else
            if h : e.2.2.2.length = w then h ▸ extractWires e.2.1 e.2.2.2 e.2.2.1 else Mat.zero)
          Mat.zero := by
      congr 1; funext acc e; cases e.1 <;> simp [evalCont, wireList?_wireTuple]
    rw [heqEval, foldl_split_exit_cont w G outs (fun e he => (houts e he).1), hB, hD]
    rw [While.Graded.returnLe_const_fixpoint, While.SuperOp.add_apply, While.SuperOp.comp_apply]

/-- **Online SWAP-Clock Adequacy Bridge (`qc_online_clock_adequacy`)**:
for any unitary loop body step `U` with initial ancilla basis state `e₀` whose compiled
source body `S` satisfies `StepCPSpec` for `(loopExitOp U e₀, loopContOp U e₀)`, the
source-level operational semantics `evalQC` after `nLoop + 1` iterations equals **both**
`Graded.returnLe` and the online SWAP-clock compiler's `cumulativeChannel` (`returnLe_eq_gradedSum`). -/
theorem qc_online_clock_adequacy {K : Type} [Scalar K] [GateInterp K]
    {w auxEnv stepFuel : Nat} {X : Ty} {S : RTerm}
    (U : Mat K (qs w ++ While.stepEnv (qs auxEnv)) (qs w ++ While.stepEnv (qs auxEnv)))
    (e₀ : Basis (While.stepEnv (qs auxEnv)))
    (hspec : StepCPSpec K w stepFuel (While.loopExitOp U e₀) (While.loopContOp U e₀) S)
    (N nLoop : Nat) (hn : nLoop ≤ N)
    (F n : Nat) (ws : List Nat) (hw : ws.length = w) (hvw : ValidWires n ws)
    (ρ : Mat K (qs n) (qs n)) (hF : (nLoop + 2) * (stepFuel + 3) ≤ F) :
    evalQC K w F (nLoop + 1) n ρ (.app (.whileVal X S) (wireTuple ws)) =
      (While.cumulativeChannel (While.loopChain e₀ U N)
        (While.e₀Pow (While.stepEnv (qs auxEnv)) e₀ (N + 1)) (nLoop + 1)).apply
        (hw ▸ extractWires n ws ρ) := by
  rw [qc_graded_adequacy hspec (nLoop + 1) F n ws hw hvw ρ hF,
      While.returnLe_eq_gradedSum e₀ U N nLoop hn]

end GradedAdequacy

end SubjectReduction

end OpSem
end Qif
