import QifProof.Sim
import QifProof.Circuit.Close
import Qif.Algebra.QOmega
import Qif.Circuit.Lower

/-!
# Correctness of the flat lowering (T5 of the backend)

**Flat semantics.**  A computational-basis configuration of the physical qubits is a map
`Cfg = Nat → Bool`; a state is an amplitude function `Cfg → K`.  A flat gate with controls `C`
and targets `T = [t₁, …, t_k]` acts by

`(g ψ)(σ) = if C holds in σ then Σ_b ⟨σ|_T | G | b⟩ · ψ(σ[T := b]) else ψ(σ)`,

where `σ|_T` reads the targets as a basis state of `k` qubit wires (big-endian, `t₁` first) and
`σ[T := b]` writes one back (`FlatGate.act`).  A gate list acts in order (`runGates`), and
`FlatCircuit.denote` is the resulting `2ⁿ × 2ⁿ` matrix on `n` qubits (qubit `0` most
significant).  The gate matrices are the trusted `Gate.mat`.

**Headline theorems** (generic scalars `[Scalar K] [CliffordT K]`):

* `Qif.lower_run`: if `lower c = .ok f`, then for every amplitude function `ψ` (arbitrary
  spectators, arbitrary entanglement) and every output basis state `y`,
  `f.run ψ (σ[f.outputs := y]) = Σₓ ⟨y|c|x⟩ · ψ(σ[f.inputs := x])`;
* `Qif.lower_layout`: the inputs are the qubits `0 … n-1`, the outputs a permutation of them,
  `xs.prod = ys.prod = 2ⁿ`, and every gate acts on distinct qubits `< n`;
* `Qif.lower_denote`: entrywise, `f.denote (place f.outputs y) (place f.inputs x) = ⟨y|c|x⟩`;
* `Qif.lower_denote_eq`: as a matrix equation,
  `f.denote = P_out ⬝ ⟦c⟧ ⬝ P_in†` with the permutation matrices of the two layouts;
* `Qif.denote_eq_of_sameLowering`: if the executable check `sameLowering c₁ c₂` succeeds, then
  `⟦c₁⟧ = ⟦c₂⟧` over every scalar type (equivalence certificates checked by `decide +kernel`).

Sanity checks at the end: `lower_muxXH` / `muxXHFlat_denote` (kernel check over `ℚ(ζ₈)` that
the two semantics agree on `mux X H`) and `lower_closeH` / `closeHFlat_denote` (the closure macro
on `SWAP ; (I ⊗ H)` lowers to `H q1; H q1; H q0`, which is `H ⊗ I ⊗ I` over every scalar type).

The proof is one structural induction (`lowerAux_spec`) on the circuit, in both directions
(`c` and `c†`), with the invariant `Realizes G L L' M`:
`runGates G ψ (σ[L' := y]) = Σₓ M y x · ψ(σ[L := x])`.
-/

namespace Qif

open Mat
open Sim (flat_append flat_regroup)

/-! ## Configurations and bit strings -/

/-- A computational-basis configuration of all physical qubits. -/
abbrev Cfg := Nat → Bool

namespace Cfg

/-- Set one qubit. -/
def set (σ : Cfg) (q : Nat) (b : Bool) : Cfg := fun i => if i = q then b else σ i

@[simp] theorem set_same (σ : Cfg) (q : Nat) (b : Bool) : set σ q b q = b := by simp [set]

theorem set_ne (σ : Cfg) {q i : Nat} (b : Bool) (h : i ≠ q) : set σ q b i = σ i := by
  simp [set, h]

theorem set_comm (σ : Cfg) {p q : Nat} (b c : Bool) (h : p ≠ q) :
    set (set σ p b) q c = set (set σ q c) p b := by
  funext i
  simp only [set]
  by_cases h1 : i = q <;> by_cases h2 : i = p <;> simp_all

end Cfg

/-- `n` qubit wires. -/
abbrev qubits (n : Nat) : Ports := List.replicate n 2

theorem prod_qubits : (n : Nat) → (qubits n).prod = 2 ^ n
  | 0 => rfl
  | n + 1 => by
    show (2 :: qubits n).prod = 2 ^ (n + 1)
    rw [List.prod_cons, prod_qubits n, Nat.pow_succ, Nat.mul_comm]

/-- The bit of `n` written on the first of `m + 1` qubits (big-endian). -/
def topBit (n m : Nat) : Bool := n / 2 ^ m % 2 == 1

/-- Write the low `|L|` bits of `n` on the qubits `L`, most significant first. -/
def writeN : List Nat → Nat → Cfg → Cfg
  | [], _, σ => σ
  | q :: L, n, σ => writeN L n (Cfg.set σ q (topBit n L.length))

/-- Read the qubits `L` as a basis state of `k` qubit wires (missing qubits read `0`). -/
def readQ : (k : Nat) → List Nat → Cfg → Basis (qubits k)
  | 0, _, _ => ()
  | k + 1, L, σ => (if σ (L.headD 0) then 1 else 0, readQ k L.tail σ)

section Bits

theorem writeN_not_mem : ∀ {L : List Nat} {i : Nat} (n : Nat) (σ : Cfg), i ∉ L →
    writeN L n σ i = σ i
  | [], _, _, _, _ => rfl
  | q :: L, i, n, σ, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [writeN]
    rw [writeN_not_mem n _ h.2, Cfg.set_ne _ _ h.1]

theorem writeN_congr : ∀ {L : List Nat} (n : Nat) {σ σ' : Cfg}, (∀ i, i ∉ L → σ i = σ' i) →
    writeN L n σ = writeN L n σ'
  | [], _, _, _, h => funext fun i => h i (by simp)
  | q :: L, n, σ, σ', h => by
    simp only [writeN]
    apply writeN_congr
    intro i hi
    simp only [Cfg.set]
    split
    · rfl
    · rename_i hq
      exact h i (by simp [hq, hi])

theorem writeN_writeN (L : List Nat) (n m : Nat) (σ : Cfg) :
    writeN L n (writeN L m σ) = writeN L n σ :=
  writeN_congr n fun _ hi => writeN_not_mem m σ hi

theorem set_writeN : ∀ {L : List Nat} {q : Nat} (n : Nat) (σ : Cfg) (b : Bool), q ∉ L →
    Cfg.set (writeN L n σ) q b = writeN L n (Cfg.set σ q b)
  | [], _, _, _, _, _ => rfl
  | p :: L, q, n, σ, b, h => by
    simp only [List.mem_cons, not_or] at h
    simp only [writeN]
    rw [set_writeN n _ b h.2, Cfg.set_comm σ _ _ (Ne.symm h.1)]

theorem writeN_comm : ∀ {L₁ L₂ : List Nat} (n₁ n₂ : Nat) (σ : Cfg), (∀ i ∈ L₁, i ∉ L₂) →
    writeN L₁ n₁ (writeN L₂ n₂ σ) = writeN L₂ n₂ (writeN L₁ n₁ σ)
  | [], _, _, _, _, _ => rfl
  | q :: L₁, L₂, n₁, n₂, σ, h => by
    simp only [writeN]
    rw [set_writeN n₂ σ _ (h q (by simp)),
      writeN_comm n₁ n₂ _ (fun i hi => h i (List.mem_cons_of_mem _ hi))]

theorem topBit_low (m n k : Nat) : topBit (m * 2 ^ (k + 1) + n) k = topBit n k := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold topBit
  have e : m * 2 ^ (k + 1) + n = n + (2 * m) * 2 ^ k := by
    rw [Nat.pow_succ]; rw [Nat.mul_comm 2 m, Nat.mul_assoc, Nat.mul_comm 2, Nat.add_comm]
  rw [e, Nat.add_mul_div_right _ _ hp, Nat.add_mul_mod_self_left]

/-- Only the low `|L|` bits are written. -/
theorem writeN_low : ∀ (L : List Nat) (m n : Nat) (σ : Cfg),
    writeN L (m * 2 ^ L.length + n) σ = writeN L n σ
  | [], _, _, _ => rfl
  | q :: L, m, n, σ => by
    simp only [writeN, List.length_cons]
    rw [topBit_low]
    have e : m * 2 ^ (L.length + 1) + n = (m * 2) * 2 ^ L.length + n := by
      rw [Nat.pow_succ, Nat.mul_comm (2 ^ L.length) 2, Nat.mul_assoc]
    rw [e, writeN_low L]

theorem writeN_low' {L : List Nat} {k : Nat} (hlen : L.length = k) (m n : Nat) (σ : Cfg) :
    writeN L (m * 2 ^ k + n) σ = writeN L n σ := by
  subst hlen; exact writeN_low L m n σ

theorem topBit_append (n₁ n₂ a b : Nat) (h : n₂ < 2 ^ b) :
    topBit (n₁ * 2 ^ b + n₂) (a + b) = topBit n₁ a := by
  have hp : 0 < 2 ^ b := Nat.two_pow_pos b
  unfold topBit
  have e : (n₁ * 2 ^ b + n₂) / 2 ^ b = n₁ := by
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h, Nat.zero_add]
  rw [Nat.pow_add, Nat.mul_comm (2 ^ a), ← Nat.div_div_eq_div_mul, e]

/-- Writing a concatenation of qubit lists. -/
theorem writeN_append : ∀ (L₁ : List Nat) {L₂ : List Nat} (n₁ n₂ : Nat) (σ : Cfg),
    n₂ < 2 ^ L₂.length →
    writeN (L₁ ++ L₂) (n₁ * 2 ^ L₂.length + n₂) σ = writeN L₂ n₂ (writeN L₁ n₁ σ)
  | [], L₂, n₁, n₂, σ, _ => writeN_low L₂ n₁ n₂ σ
  | q :: L₁, L₂, n₁, n₂, σ, h => by
    simp only [List.cons_append, writeN, List.length_append]
    rw [topBit_append n₁ n₂ _ _ h, writeN_append L₁ n₁ n₂ _ h]

theorem topBit_digit (k : Nat) (i : Fin 2) (n : Nat) (h : n < 2 ^ k) :
    topBit (2 ^ k * i.val + n) k = (i.val == 1) := by
  have hp : 0 < 2 ^ k := Nat.two_pow_pos k
  unfold topBit
  rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hp, Nat.div_eq_of_lt h,
    Nat.zero_add, Nat.mod_eq_of_lt i.isLt]

theorem fin2_of_bit (i : Fin 2) : (if (i.val == 1) = true then (1 : Fin 2) else 0) = i := by
  rcases fin2_cases i with rfl | rfl <;> rfl

/-- Reading back what was written. -/
theorem readQ_writeN : ∀ (k : Nat) {L : List Nat}, L.Nodup → L.length = k →
    ∀ (b : Basis (qubits k)) (σ : Cfg), readQ k L (writeN L (Basis.flat b) σ) = b
  | 0, _, _, _, (), _ => rfl
  | k + 1, [], _, h, _, _ => by simp at h
  | k + 1, q :: L, hnd, hlen, (i, b), σ => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hb := Basis.flat_lt b
    rw [prod_qubits] at hb
    have e : writeN (q :: L) (Basis.flat (xs := qubits (k + 1)) (i, b)) σ =
        writeN L (Basis.flat b) (Cfg.set σ q (i.val == 1)) := by
      show writeN L ((qubits k).prod * i.val + Basis.flat b)
        (Cfg.set σ q (topBit ((qubits k).prod * i.val + Basis.flat b) L.length)) = _
      rw [prod_qubits, hlen, topBit_digit k i _ hb, Nat.mul_comm, writeN_low' hlen]
    show ((if writeN (q :: L) (Basis.flat (xs := qubits (k + 1)) (i, b)) σ q then 1 else 0),
        readQ k L (writeN (q :: L) (Basis.flat (xs := qubits (k + 1)) (i, b)) σ)) = (i, b)
    rw [e, writeN_not_mem _ _ hnd.1, Cfg.set_same, fin2_of_bit, readQ_writeN k hnd.2 hlen b]

/-- Writing back what was read. -/
theorem writeN_readQ : ∀ (k : Nat) {L : List Nat}, L.Nodup → L.length = k →
    ∀ (ρ σ : Cfg), (∀ i, i ∉ L → ρ i = σ i) → writeN L (Basis.flat (readQ k L ρ)) σ = ρ
  | 0, [], _, _, ρ, σ, h => (funext fun i => h i (by simp)).symm
  | 0, _ :: _, _, h, _, _, _ => by simp at h
  | k + 1, [], _, h, _, _, _ => by simp at h
  | k + 1, q :: L, hnd, hlen, ρ, σ, h => by
    simp only [List.nodup_cons] at hnd
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    have hb := Basis.flat_lt (readQ k L ρ)
    rw [prod_qubits] at hb
    show writeN L ((qubits k).prod * (if ρ q then (1 : Fin 2) else 0).val +
        Basis.flat (readQ k L ρ))
      (Cfg.set σ q (topBit ((qubits k).prod * (if ρ q then (1 : Fin 2) else 0).val +
        Basis.flat (readQ k L ρ)) L.length)) = ρ
    rw [prod_qubits, hlen, topBit_digit k _ _ hb, Nat.mul_comm, writeN_low' hlen]
    apply writeN_readQ k hnd.2 hlen
    intro i hi
    simp only [Cfg.set]
    split
    · rename_i hiq; subst hiq; cases ρ i <;> rfl
    · rename_i hiq; exact h i (by simp [hiq, hi])

end Bits

/-! ## Flat semantics -/

section Sem
variable {K : Type} [Scalar K] [CliffordT K]

/-- The matrix of a qubit gate: the trusted `Gate.mat`, on `arity` qubit wires. -/
def QGate.mat : (g : QGate) → Mat K (qubits g.arity) (qubits g.arity)
  | .x => Gate.x.mat
  | .y => Gate.y.mat
  | .z => Gate.z.mat
  | .h => Gate.h.mat
  | .s => Gate.s.mat
  | .sdg => Gate.sdg.mat
  | .t => Gate.t.mat
  | .tdg => Gate.tdg.mat
  | .cx => Gate.cx.mat
  | .cz => Gate.cz.mat
  | .swap => Gate.swap.mat
  | .ccx => Gate.ccx.mat

/-- `QGate.mat` is `Gate.mat` of the structured gate. -/
theorem QGate.mat_eq (g : QGate) :
    (g.mat : Mat K _ _) = Mat.castPorts g.toGate_ports g.toGate_ports (g.toGate.mat : Mat K _ _) := by
  cases g <;> rfl

/-- The controls of a gate hold in `σ`. -/
def FlatGate.ctrlOK (g : FlatGate) (σ : Cfg) : Bool := g.ctrls.all fun c => σ c.1 == c.2

/-- **Action of a flat gate** on an amplitude function `ψ : Cfg → K` (a state of all qubits):
if the controls hold, the gate matrix acts on the targets (read big-endian), otherwise nothing
happens. -/
def FlatGate.act (g : FlatGate) (ψ : Cfg → K) (σ : Cfg) : K :=
  if g.ctrlOK σ then
    bsum (qubits g.gate.arity) fun b =>
      g.gate.mat (readQ g.gate.arity g.targets σ) b * ψ (writeN g.targets (Basis.flat b) σ)
  else ψ σ

/-- A gate list acts in execution order. -/
def runGates : List FlatGate → (Cfg → K) → Cfg → K
  | [], ψ => ψ
  | g :: gs, ψ => runGates gs (g.act ψ)

namespace FlatCircuit

/-- The action of a flat circuit on states of all qubits. -/
def run (f : FlatCircuit) (ψ : Cfg → K) : Cfg → K := runGates f.gates ψ

/-- The all-`|0⟩` configuration. -/
def cfg0 : Cfg := fun _ => false

/-- The configuration of an `n`-qubit basis state (wire `i` = qubit `i`). -/
def cfgOf (n : Nat) (b : Basis (qubits n)) : Cfg := writeN (List.range n) (Basis.flat b) cfg0

/-- **The matrix of a flat circuit** on its `n` qubits (qubit `0` most significant):
column `x` is the circuit applied to the basis state `|x⟩`. -/
def denote (f : FlatCircuit) : Mat K (qubits f.nQubits) (qubits f.nQubits) :=
  fun y x => f.run (fun σ => if readQ f.nQubits (List.range f.nQubits) σ = x then 1 else 0)
    (cfgOf f.nQubits y)

/-- The `n`-qubit basis state carrying `y` on the qubits `L`, big-endian (`|0⟩` elsewhere). -/
def place {ys : Ports} (n : Nat) (L : List Nat) (y : Basis ys) : Basis (qubits n) :=
  readQ n (List.range n) (writeN L (Basis.flat y) cfg0)

end FlatCircuit

theorem runGates_append (G₁ G₂ : List FlatGate) (ψ : Cfg → K) :
    runGates (G₁ ++ G₂) ψ = runGates G₂ (runGates G₁ ψ) := by
  induction G₁ generalizing ψ with
  | nil => rfl
  | cons g G ih => exact ih _

theorem act_addCtrl (g : FlatGate) (q : Nat) (p : Bool) (ψ : Cfg → K) (σ : Cfg) :
    (g.addCtrl q p).act ψ σ = if σ q = p then g.act ψ σ else ψ σ := by
  by_cases h : σ q = p
  · subst h
    have e : (σ q == σ q) = true := beq_self_eq_true _
    simp only [FlatGate.act, FlatGate.addCtrl, FlatGate.ctrlOK, List.all_cons, e, Bool.true_and,
      ite_true]
    rfl
  · simp [FlatGate.act, FlatGate.addCtrl, FlatGate.ctrlOK, h]

/-- A gate that does not target `q` keeps the value of `q`. -/
theorem act_congr_q (g : FlatGate) {q : Nat} (hq : q ∉ g.targets) (b : Bool) {ψ₁ ψ₂ : Cfg → K}
    (h : ∀ ρ : Cfg, ρ q = b → ψ₁ ρ = ψ₂ ρ) (ρ : Cfg) (hρ : ρ q = b) :
    g.act ψ₁ ρ = g.act ψ₂ ρ := by
  unfold FlatGate.act
  split
  · exact bsum_congr fun x => by rw [h _ (by rw [writeN_not_mem _ _ hq, hρ])]
  · exact h ρ hρ

theorem runGates_congr_q : ∀ (G : List FlatGate) {q : Nat}, (∀ g ∈ G, q ∉ g.targets) →
    ∀ (b : Bool) {ψ₁ ψ₂ : Cfg → K}, (∀ ρ : Cfg, ρ q = b → ψ₁ ρ = ψ₂ ρ) →
    ∀ ρ : Cfg, ρ q = b → runGates G ψ₁ ρ = runGates G ψ₂ ρ
  | [], _, _, _, _, _, h, ρ, hρ => h ρ hρ
  | g :: G, _, hq, b, _, _, h, ρ, hρ =>
    runGates_congr_q G (fun g' hg' => hq g' (List.mem_cons_of_mem _ hg')) b
      (act_congr_q g (hq g List.mem_cons_self) b h) ρ hρ

/-- **Adding a control to every gate of a list** makes the whole list conditional, provided no
gate targets the control qubit. -/
theorem runGates_addCtrl : ∀ (G : List FlatGate) {q : Nat} (p : Bool), (∀ g ∈ G, q ∉ g.targets) →
    ∀ (ψ : Cfg → K) (σ : Cfg),
    runGates (G.map (FlatGate.addCtrl q p)) ψ σ = if σ q = p then runGates G ψ σ else ψ σ
  | [], q, p, _, ψ, σ => by by_cases h : σ q = p <;> simp [runGates, h]
  | g :: G, q, p, hq, ψ, σ => by
    have hq' : ∀ g' ∈ G, q ∉ g'.targets := fun g' hg' => hq g' (List.mem_cons_of_mem _ hg')
    simp only [List.map_cons, runGates]
    rw [runGates_addCtrl G p hq']
    by_cases h : σ q = p
    · simp only [h, ite_true]
      exact runGates_congr_q G hq' p (fun ρ hρ => by rw [act_addCtrl]; simp [hρ]) σ h
    · simp only [h, ite_false]
      rw [act_addCtrl]; simp [h]

omit [CliffordT K] in
/-- Sum against a permutation matrix. -/
theorem bsum_ofFun_mul {xs ys : Ports} (σf : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hστ : ∀ x y, σf x = y ↔ x = τ y) (y : Basis ys) (F : Basis xs → K) :
    bsum xs (fun x => (Mat.ofFun σf : Mat K xs ys) y x * F x) = F (τ y) := by
  have : (fun x => (Mat.ofFun σf : Mat K xs ys) y x * F x) =
      (fun x => if x = τ y then F x else 0) := by
    funext x
    rw [Mat.ofFun_apply]
    by_cases hx : x = τ y
    · simp [hx, (hστ (τ y) y).mpr rfl]
    · have : ¬ σf x = y := fun e => hx ((hστ x y).mp e)
      simp [hx, this]
  rw [this, bsum_ite_eq]

/-- An uncontrolled gate on distinct targets acts by its matrix. -/
theorem act_gate (q : QGate) {L : List Nat} (hL : L.Nodup) (hlen : L.length = q.arity)
    (ψ : Cfg → K) (σ : Cfg) (y : Basis (qubits q.arity)) :
    (FlatGate.mk q [] L).act ψ (writeN L (Basis.flat y) σ) =
      bsum (qubits q.arity) (fun x => q.mat y x * ψ (writeN L (Basis.flat x) σ)) := by
  simp only [FlatGate.act, FlatGate.ctrlOK, List.all_nil, ite_true]
  rw [readQ_writeN _ hL hlen]
  apply bsum_congr
  intro x
  rw [writeN_writeN]

end Sem

/-! ## Swaps and the layout fix-up -/

theorem swapNat_swapNat (a b i : Nat) : swapNat a b (swapNat a b i) = i := by
  unfold swapNat
  by_cases h1 : i = a <;> by_cases h2 : i = b <;> simp_all

theorem swapNat_inj {a b i j : Nat} : swapNat a b i = swapNat a b j ↔ i = j :=
  ⟨fun h => by rw [← swapNat_swapNat a b i, h, swapNat_swapNat], fun h => h ▸ rfl⟩

theorem swapNat_left (a b : Nat) : swapNat a b a = b := by simp [swapNat]

theorem swapNat_right (a b : Nat) : swapNat a b b = a := by
  unfold swapNat; by_cases h : b = a <;> simp [h]

theorem swapNat_of_ne {a b i : Nat} (ha : i ≠ a) (hb : i ≠ b) : swapNat a b i = i := by
  simp [swapNat, ha, hb]

/-- Relabelling the write positions by a transposition. -/
theorem writeN_map_swap (a b : Nat) : ∀ (L : List Nat) (n : Nat) (ρ : Cfg),
    (fun i => writeN (L.map (swapNat a b)) n ρ (swapNat a b i)) =
      writeN L n (fun i => ρ (swapNat a b i))
  | [], _, _ => rfl
  | q :: L, n, ρ => by
    simp only [List.map_cons, writeN, List.length_map]
    rw [writeN_map_swap a b L n]
    congr 1
    funext i
    simp only [Cfg.set, swapNat_inj]

theorem nodup_map_swap (a b : Nat) : ∀ {L : List Nat}, L.Nodup → (L.map (swapNat a b)).Nodup
  | [], _ => List.nodup_nil
  | q :: L, h => by
    simp only [List.nodup_cons] at h
    simp only [List.map_cons, List.nodup_cons, List.mem_map, not_exists, not_and]
    exact ⟨fun x hx e => h.1 (swapNat_inj.mp e ▸ hx), nodup_map_swap a b h.2⟩

section Swap
variable {K : Type} [Scalar K] [CliffordT K]

/-- An uncontrolled SWAP of two distinct qubits exchanges their values. -/
theorem act_swap {a b : Nat} (hab : a ≠ b) (ψ : Cfg → K) (ρ : Cfg) :
    (FlatGate.swapGate a b).act ψ ρ = ψ (fun i => ρ (swapNat a b i)) := by
  simp only [FlatGate.swapGate, FlatGate.act, FlatGate.ctrlOK, List.all_nil, ite_true]
  refine (bsum_ofFun_mul (K := K) (xs := qubits 2) (ys := qubits 2) swapPerm swapPerm
    (fun x y => ⟨fun e => by rw [← e, swapPerm_invol], fun e => by rw [e, swapPerm_invol]⟩)
    (readQ 2 [a, b] ρ) (fun x => ψ (writeN [a, b] (Basis.flat x) ρ))).trans ?_
  congr 1
  funext i
  have hba : b ≠ a := Ne.symm hab
  cases hra : ρ a <;> cases hrb : ρ b <;>
    by_cases h1 : i = a <;> by_cases h2 : i = b <;>
    simp_all [readQ, swapPerm, writeN, topBit, Cfg.set, swapNat] <;> decide

/-- **The layout fix-up**: run on data laid out on `tgt`, the SWAPs `fixup cur tgt` read it as
laid out on `cur`; i.e. they move data from the layout `cur` to the layout `tgt`. -/
theorem fixup_spec : ∀ (tgt cur : List Nat), cur.Nodup → tgt.Nodup →
    tgt.length = cur.length → (∀ t ∈ tgt, t ∈ cur) →
    ∀ (ψ : Cfg → K) (n : Nat) (σ : Cfg),
      runGates (fixup cur tgt) ψ (writeN tgt n σ) = ψ (writeN cur n σ)
  | [], [], _, _, _, _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _, _, _, _ => by simp at h
  | _ :: _, [], _, _, h, _, _, _, _ => by simp at h
  | t :: ts, c :: cs, hc, ht, hlen, hsub, ψ, n, σ => by
    simp only [List.nodup_cons] at hc ht
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
    simp only [fixup]
    split
    · rename_i hct
      subst hct
      have hsub' : ∀ e ∈ ts, e ∈ cs := fun e he => by
        rcases List.mem_cons.mp (hsub e (List.mem_cons_of_mem _ he)) with h | h
        · exact absurd (h ▸ he) ht.1
        · exact h
      simp only [writeN]
      rw [fixup_spec ts cs hc.2 ht.2 hlen hsub', hlen]
    · rename_i hct
      have htc : t ∈ cs := by
        rcases List.mem_cons.mp (hsub t List.mem_cons_self) with h | h
        · exact absurd h.symm hct
        · exact h
      have hsub' : ∀ e ∈ ts, e ∈ cs.map (swapNat c t) := fun e he => by
        rw [List.mem_map]
        have het : e ≠ t := fun h => ht.1 (h ▸ he)
        rcases List.mem_cons.mp (hsub e (List.mem_cons_of_mem _ he)) with h | h
        · exact ⟨t, htc, by rw [h, swapNat_right]⟩
        · exact ⟨e, h, swapNat_of_ne (fun h' => hc.1 (h' ▸ h)) het⟩
      simp only [runGates, writeN]
      rw [fixup_spec ts (cs.map (swapNat c t)) (nodup_map_swap c t hc.2) ht.2
        (by rw [List.length_map, hlen]) hsub', act_swap hct, writeN_map_swap]
      congr 1
      have e1 : (fun i => Cfg.set σ t (topBit n ts.length) (swapNat c t i)) =
          Cfg.set (fun i => σ (swapNat c t i)) c (topBit n cs.length) := by
        funext i
        simp only [Cfg.set, hlen]
        by_cases hi : i = c
        · subst hi; simp [swapNat_left]
        · have : swapNat c t i ≠ t := fun e => hi (by
            rw [← swapNat_swapNat c t i, e, swapNat_right])
          simp [hi, this]
      rw [e1]
      apply writeN_congr
      intro i hi
      simp only [Cfg.set]
      split
      · rfl
      · rename_i hic
        rw [swapNat_of_ne hic (fun h => hi (h ▸ htc))]

end Swap

/-- The fix-up SWAPs act on two distinct qubits of `cur` or `tgt`, without controls. -/
theorem fixup_wf : ∀ (tgt cur : List Nat), ∀ g ∈ fixup cur tgt,
    g.support.Nodup ∧ ∀ i ∈ g.support, i ∈ cur ∨ i ∈ tgt
  | [], cur, g, hg => by
    rw [show fixup cur [] = [] by cases cur <;> rfl] at hg
    simp at hg
  | _ :: _, [], g, hg => by
    rw [show fixup [] _ = [] from rfl] at hg
    simp at hg
  | t :: ts, c :: cs, g, hg => by
    simp only [fixup] at hg
    split at hg
    · rename_i hct
      obtain ⟨h1, h2⟩ := fixup_wf ts cs g hg
      refine ⟨h1, fun i hi => ?_⟩
      rcases h2 i hi with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr (List.mem_cons_of_mem _ h)
    · rename_i hct
      rcases List.mem_cons.mp hg with hg | hg
      · subst hg
        refine ⟨by simp [FlatGate.support, FlatGate.swapGate, hct], fun i hi => ?_⟩
        simp only [FlatGate.support, FlatGate.swapGate, List.map_nil, List.nil_append,
          List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with rfl | rfl
        · exact Or.inl List.mem_cons_self
        · exact Or.inr List.mem_cons_self
      · obtain ⟨h1, h2⟩ := fixup_wf ts (cs.map (swapNat c t)) g hg
        refine ⟨h1, fun i hi => ?_⟩
        rcases h2 i hi with h | h
        · obtain ⟨e, he, rfl⟩ := List.mem_map.mp h
          unfold swapNat
          split
          · exact Or.inr List.mem_cons_self
          · split
            · exact Or.inl List.mem_cons_self
            · exact Or.inl (List.mem_cons_of_mem _ he)
        · exact Or.inr (List.mem_cons_of_mem _ h)

/-! ## The induction invariant -/

/-- Structural invariants of a lowered piece with input layout `L`, output layout `L'` and
output wires `ys`: the output layout is a reordering of the input layout, every gate acts on
distinct qubits of `L`, and the output wires have `2^|L'|` basis states. -/
structure Good (G : List FlatGate) (L L' : List Nat) (ys : Ports) : Prop where
  perm : L'.Perm L
  wf : ∀ g ∈ G, g.support.Nodup ∧ ∀ i ∈ g.support, i ∈ L
  prod : ys.prod = 2 ^ L'.length

theorem support_addCtrl (g : FlatGate) (q : Nat) (p : Bool) :
    (g.addCtrl q p).support = q :: g.support := rfl

theorem good_nil {L : List Nat} {ys : Ports} (h : ys.prod = 2 ^ L.length) : Good [] L L ys :=
  ⟨List.Perm.refl L, fun _ hg => absurd hg List.not_mem_nil, h⟩

theorem good_comp {L M O : List Nat} {ys zs : Ports} {G₁ G₂ : List FlatGate}
    (h₁ : Good G₁ L M ys) (h₂ : Good G₂ M O zs) : Good (G₁ ++ G₂) L O zs where
  perm := h₂.perm.trans h₁.perm
  wf g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact h₁.wf g hg
    · exact ⟨(h₂.wf g hg).1, fun i hi => h₁.perm.mem_iff.mp ((h₂.wf g hg).2 i hi)⟩
  prod := h₂.prod

theorem good_par {La Lb A B : List Nat} {ys vs : Ports} {G₁ G₂ : List FlatGate}
    (h₁ : Good G₁ La A ys) (h₂ : Good G₂ Lb B vs) : Good (G₁ ++ G₂) (La ++ Lb) (A ++ B) (ys ++ vs) where
  perm := h₁.perm.append h₂.perm
  wf g hg := by
    rcases List.mem_append.mp hg with hg | hg
    · exact ⟨(h₁.wf g hg).1, fun i hi => List.mem_append_left _ ((h₁.wf g hg).2 i hi)⟩
    · exact ⟨(h₂.wf g hg).1, fun i hi => List.mem_append_right _ ((h₂.wf g hg).2 i hi)⟩
  prod := by rw [List.prod_append, h₁.prod, h₂.prod, List.length_append, Nat.pow_add]

theorem good_mux {a o₀ o₁ : List Nat} {q : Nat} {ys : Ports} {G₀ G₁ : List FlatGate}
    (hq : q ∉ a) (h₀ : Good G₀ a o₀ ys) (h₁ : Good G₁ a o₁ ys) :
    Good ((G₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++ G₁.map (FlatGate.addCtrl q true))
      (a ++ [q]) (o₁ ++ [q]) (ys ++ [2]) where
  perm := h₁.perm.append_right [q]
  wf g hg := by
    have key : ∀ g' : FlatGate, (g'.support.Nodup ∧ ∀ i ∈ g'.support, i ∈ a) → ∀ p : Bool,
        (g'.addCtrl q p).support.Nodup ∧ ∀ i ∈ (g'.addCtrl q p).support, i ∈ a ++ [q] := by
      intro g' ⟨hn, hm⟩ p
      rw [support_addCtrl]
      refine ⟨List.nodup_cons.mpr ⟨fun h => hq (hm q h), hn⟩, fun i hi => ?_⟩
      rcases List.mem_cons.mp hi with rfl | hi
      · exact List.mem_append_right _ List.mem_cons_self
      · exact List.mem_append_left _ (hm i hi)
    rcases List.mem_append.mp hg with hg | hg
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      refine key g' ?_ false
      rcases List.mem_append.mp hg' with hg' | hg'
      · exact h₀.wf g' hg'
      · obtain ⟨hn, hm⟩ := fixup_wf o₁ o₀ g' hg'
        refine ⟨hn, fun i hi => ?_⟩
        rcases hm i hi with h | h
        · exact h₀.perm.mem_iff.mp h
        · exact h₁.perm.mem_iff.mp h
    · obtain ⟨g', hg', rfl⟩ := List.mem_map.mp hg
      exact key g' (h₁.wf g' hg') true
  prod := by
    rw [List.prod_append, h₁.prod, List.length_append, Nat.pow_add]; rfl

section Spec
variable {K : Type} [Scalar K] [CliffordT K]

/-- **The induction invariant.**  The gate list `G` realizes `M : Mat K xs ys` from the input
layout `L` to the output layout `L'`: for every state `ψ` of all qubits, every spectator
configuration `σ` and every output basis state `y`,
`(G ψ)(σ[L' := y]) = Σₓ ⟨y|M|x⟩ · ψ(σ[L := x])`. -/
def Realizes {xs ys : Ports} (G : List FlatGate) (L L' : List Nat) (M : Mat K xs ys) : Prop :=
  ∀ (ψ : Cfg → K) (σ : Cfg) (y : Basis ys),
    runGates G ψ (writeN L' (Basis.flat y) σ) =
      bsum xs (fun x => M y x * ψ (writeN L (Basis.flat x) σ))

omit [Scalar K] [CliffordT K] in
theorem writeN_flat_append {xs ys : Ports} (L₁ L₂ : List Nat) (a : Basis xs) (b : Basis ys)
    (h : ys.prod = 2 ^ L₂.length) (σ : Cfg) :
    writeN (L₁ ++ L₂) (Basis.flat (Basis.append a b)) σ =
      writeN L₂ (Basis.flat b) (writeN L₁ (Basis.flat a) σ) := by
  rw [flat_append, h]
  exact writeN_append L₁ _ _ σ (h ▸ Basis.flat_lt b)

/-- Relabellings (`id`, `regroup`) emit nothing. -/
theorem realizes_relabel {xs ys : Ports} (L : List Nat) (σf : Basis xs → Basis ys)
    (τ : Basis ys → Basis xs) (hστ : ∀ x y, σf x = y ↔ x = τ y)
    (hflat : ∀ y, Basis.flat (τ y) = Basis.flat y) :
    Realizes [] L L (Mat.ofFun σf : Mat K xs ys) := by
  intro ψ σ y
  rw [bsum_ofFun_mul σf τ hστ y (fun x => ψ (writeN L (Basis.flat x) σ)), hflat]
  rfl

/-- A block swap is a free relabelling of two blocks of qubits. -/
theorem realizes_bswap (xs ys : Ports) {L : List Nat} {k : Nat} (hk : xs.prod = 2 ^ k)
    (hkL : k ≤ L.length) (hL : L.Nodup) (hP : (xs ++ ys).prod = 2 ^ L.length) :
    Good [] L (L.drop k ++ L.take k) (ys ++ xs) ∧
      Realizes [] L (L.drop k ++ L.take k) (Mat.bswapMat xs ys : Mat K _ _) := by
  have hla : (L.take k).length = k := by rw [List.length_take]; omega
  have hlb : (L.drop k).length = L.length - k := List.length_drop
  have hys : ys.prod = 2 ^ (L.drop k).length := by
    have : 2 ^ k * ys.prod = 2 ^ k * 2 ^ (L.length - k) := by
      rw [← hk, ← List.prod_append, hP, hk, ← Nat.pow_add, Nat.add_sub_cancel' hkL]
    rw [hlb]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) this
  have hxs : xs.prod = 2 ^ (L.take k).length := by rw [hla]; exact hk
  have hnd := List.nodup_append.mp (by rw [List.take_append_drop]; exact hL :
    (L.take k ++ L.drop k).Nodup)
  refine ⟨⟨?_, fun _ hg => absurd hg List.not_mem_nil, ?_⟩, ?_⟩
  · exact List.perm_append_comm.trans (by rw [List.take_append_drop])
  · rw [List.prod_append, hys, hxs, List.length_append, Nat.pow_add]
  · intro ψ σ y
    refine Eq.trans ?_ (bsum_ofFun_mul (K := K) (Basis.bswap (xs := xs) (ys := ys))
      (Basis.bswap (xs := ys) (ys := xs)) Basis.bswap_iff y
      (fun x => ψ (writeN L (Basis.flat x) σ))).symm
    rw [← Basis.append_split y, Basis.bswap_append]
    show ψ _ = ψ _
    conv => rhs; rw [← List.take_append_drop k L]
    rw [writeN_flat_append _ _ _ _ hxs, writeN_flat_append _ _ _ _ hys]
    rw [writeN_comm _ _ _ (fun i hi hi' => hnd.2.2 i hi' i hi rfl)]

/-- Sequential composition concatenates. -/
theorem realizes_comp {xs ys zs : Ports} {L M O : List Nat} {G₁ G₂ : List FlatGate}
    {A₁ : Mat K xs ys} {A₂ : Mat K ys zs} (r₁ : Realizes G₁ L M A₁) (r₂ : Realizes G₂ M O A₂) :
    Realizes (G₁ ++ G₂) L O (A₂ ⬝ A₁) := by
  intro ψ σ z
  rw [runGates_append, r₂ _ σ z]
  simp only [r₁ ψ σ, Mat.mul_apply, bsum_mul_left, bsum_mul_right]
  rw [bsum_comm]
  apply bsum_congr; intro x; apply bsum_congr; intro y
  exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm

/-- Parallel composition on disjoint qubits. -/
theorem realizes_par {xs ys us vs : Ports} {La Lb A B : List Nat} {G₁ G₂ : List FlatGate}
    {M₁ : Mat K xs ys} {M₂ : Mat K us vs} (hdis : ∀ i ∈ La, i ∉ Lb) (hA : ∀ i ∈ A, i ∈ La)
    (hus : us.prod = 2 ^ Lb.length) (hvs : vs.prod = 2 ^ B.length)
    (r₁ : Realizes G₁ La A M₁) (r₂ : Realizes G₂ Lb B M₂) :
    Realizes (G₁ ++ G₂) (La ++ Lb) (A ++ B) (M₁ ⊗ₖ M₂) := by
  intro ψ σ y
  rw [← Basis.append_split y]
  generalize (Basis.split y).1 = y₁
  generalize (Basis.split y).2 = y₂
  rw [runGates_append, writeN_flat_append _ _ _ _ hvs, r₂, bsum_append]
  have e1 : ∀ x₂ : Basis us, runGates G₁ ψ (writeN Lb (Basis.flat x₂) (writeN A (Basis.flat y₁) σ)) =
      bsum xs (fun x₁ => M₁ y₁ x₁ * ψ (writeN Lb (Basis.flat x₂) (writeN La (Basis.flat x₁) σ))) := by
    intro x₂
    rw [← writeN_comm _ _ _ (fun i hi hi' => hdis i (hA i hi) hi'), r₁]
    apply bsum_congr; intro x₁
    rw [writeN_comm _ _ _ (fun i hi hi' => hdis i hi hi')]
  simp only [e1, Mat.kron_apply_append, writeN_flat_append _ _ _ _ hus, bsum_mul_left]
  rw [bsum_comm]
  apply bsum_congr; intro x₁; apply bsum_congr; intro x₂
  grind

/-- **Coherent control.** -/
theorem realizes_mux {xs ys : Ports} {a o₀ o₁ : List Nat} {q : Nat} {G₀ G₁ : List FlatGate}
    {M₀ M₁ : Mat K xs ys} (hq : q ∉ a) (ha : a.Nodup)
    (h₀ : Good G₀ a o₀ ys) (h₁ : Good G₁ a o₁ ys)
    (r₀ : Realizes G₀ a o₀ M₀) (r₁ : Realizes G₁ a o₁ M₁) :
    Realizes ((G₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++
        G₁.map (FlatGate.addCtrl q true)) (a ++ [q]) (o₁ ++ [q]) (Mat.mux M₀ M₁) := by
  have hq₀ : q ∉ o₀ := fun h => hq (h₀.perm.mem_iff.mp h)
  have hq₁ : q ∉ o₁ := fun h => hq (h₁.perm.mem_iff.mp h)
  have hA : ∀ g ∈ G₀ ++ fixup o₀ o₁, q ∉ g.targets := by
    intro g hg ht
    rcases List.mem_append.mp hg with hg | hg
    · exact hq ((h₀.wf g hg).2 q (List.mem_append_right _ ht))
    · rcases (fixup_wf o₁ o₀ g hg).2 q (List.mem_append_right _ ht) with h | h
      · exact hq₀ h
      · exact hq₁ h
  have hB : ∀ g ∈ G₁, q ∉ g.targets := fun g hg ht =>
    hq ((h₁.wf g hg).2 q (List.mem_append_right _ ht))
  have e2 : ∀ {zs : Ports} (L : List Nat) (z : Basis zs) (c : Fin 2) (σ : Cfg), q ∉ L →
      writeN (L ++ [q]) (Basis.flat (Basis.append (ys := [2]) z (c, ()))) σ =
        writeN L (Basis.flat z) (Cfg.set σ q (c.val == 1)) := by
    intro zs L z c σ hqL
    rw [writeN_flat_append (ys := [2]) L [q] z (c, ()) rfl]
    show Cfg.set (writeN L (Basis.flat z) σ) q (topBit (Basis.flat (xs := [2]) (c, ())) 0) = _
    rw [set_writeN _ _ _ hqL]
    rcases fin2_cases c with rfl | rfl <;> rfl
  have hn₀ : o₀.Nodup := h₀.perm.nodup_iff.mpr ha
  have hn₁ : o₁.Nodup := h₁.perm.nodup_iff.mpr ha
  have hfix := fixup_spec (K := K) o₁ o₀ hn₀ hn₁
    (by rw [h₁.perm.length_eq, h₀.perm.length_eq])
    (fun t ht => h₀.perm.mem_iff.mpr (h₁.perm.mem_iff.mp ht))
  intro ψ σ y
  obtain ⟨y', cb, rfl⟩ : ∃ (y' : Basis ys) (cb : Fin 2),
      y = Basis.append (ys := [2]) y' (cb, ()) :=
    ⟨(Basis.split y).1, (Basis.split y).2.1, (Basis.append_split y).symm⟩
  rw [e2 o₁ y' cb σ hq₁, runGates_append, runGates_addCtrl G₁ true hB, bsum_append]
  have hR : ∀ x' : Basis xs, bsum [2] (fun c => Mat.mux M₀ M₁ (Basis.append (ys := [2]) y' (cb, ()))
      (Basis.append x' c) * ψ (writeN (a ++ [q]) (Basis.flat (Basis.append x' c)) σ)) =
      (if cb = 0 then M₀ y' x' else M₁ y' x') *
        ψ (writeN a (Basis.flat x') (Cfg.set σ q (cb.val == 1))) := by
    intro x'
    rw [bsum_single]
    have hi : ∀ c : Fin 2, Mat.mux M₀ M₁ (Basis.append (ys := [2]) y' (cb, ()))
        (Basis.append (ys := [2]) x' (c, ())) *
        ψ (writeN (a ++ [q]) (Basis.flat (Basis.append (ys := [2]) x' (c, ()))) σ) =
        if cb = c then (if cb = 0 then M₀ y' x' else M₁ y' x') *
          ψ (writeN a (Basis.flat x') (Cfg.set σ q (cb.val == 1))) else 0 := by
      intro c
      rw [Mat.mux_apply, e2 a x' c σ hq]
      by_cases hc : cb = c
      · subst hc; simp
      · simp [hc]
    rw [fsum_congr hi, fsum_ite_eq']
  simp only [hR]
  rw [writeN_not_mem _ _ hq₁, Cfg.set_same]
  rcases fin2_cases cb with rfl | rfl
  · -- control `|0⟩`: arm 0, then the fix-up, both active
    simp only [show ((0 : Fin 2).val == 1) = false from rfl, Bool.false_eq_true, ite_false,
      ite_true]
    rw [runGates_addCtrl _ false hA, writeN_not_mem _ _ hq₁, Cfg.set_same]
    simp only [ite_true]
    rw [runGates_append, hfix, r₀]
  · -- control `|1⟩`: arm 1 only
    simp only [show ((1 : Fin 2).val == 1) = true from rfl, ite_true,
      show ((1 : Fin 2) = 0) = False from by decide, ite_false]
    rw [r₁]
    apply bsum_congr; intro x'
    rw [runGates_addCtrl _ false hA, writeN_not_mem _ _ hq, Cfg.set_same]
    simp

/-- A gate on its own wires. -/
theorem realizes_gate (q : QGate) {L : List Nat} (hL : L.Nodup) (hlen : L.length = q.arity) :
    Realizes [FlatGate.mk q [] L] L L (q.mat : Mat K _ _) :=
  fun ψ σ y => act_gate q hL hlen ψ σ y

theorem realizes_cast {xs xs' ys ys' : Ports} {G : List FlatGate} {L L' : List Nat}
    {M : Mat K xs ys} (h₁ : xs = xs') (h₂ : ys = ys') (r : Realizes G L L' M) :
    Realizes G L L' (Mat.castPorts h₁ h₂ M) := by
  subst h₁; subst h₂; exact r

/-- The matrix of the adjoint qubit gate is the adjoint matrix (from the trusted
`Gate.mat_adj`). -/
theorem QGate.mat_adj (q : QGate) :
    Mat.castPorts (congrArg qubits q.arity_adj) (congrArg qubits q.arity_adj)
      (q.adj.mat : Mat K _ _) = (q.mat : Mat K _ _)† := by
  cases q
  all_goals first
    | exact Gate.mat_adj Gate.x | exact Gate.mat_adj Gate.y | exact Gate.mat_adj Gate.z
    | exact Gate.mat_adj Gate.h | exact Gate.mat_adj Gate.s | exact Gate.mat_adj Gate.sdg
    | exact Gate.mat_adj Gate.t | exact Gate.mat_adj Gate.tdg | exact Gate.mat_adj Gate.cx
    | exact Gate.mat_adj Gate.cz | exact Gate.mat_adj Gate.swap | exact Gate.mat_adj Gate.ccx

/-- The adjoint gate on its own wires. -/
theorem realizes_gate_adj (q : QGate) {L : List Nat} (hL : L.Nodup) (hlen : L.length = q.arity) :
    Realizes [FlatGate.mk q.adj [] L] L L ((q.mat : Mat K _ _)†) := by
  rw [← QGate.mat_adj]
  exact realizes_cast _ _ (realizes_gate q.adj hL (hlen.trans q.arity_adj.symm))

theorem realizes_uncast {xs xs' ys ys' : Ports} {G : List FlatGate} {L L' : List Nat}
    {M : Mat K xs ys} (h₁ : xs = xs') (h₂ : ys = ys')
    (r : Realizes G L L' (Mat.castPorts h₁ h₂ M)) : Realizes G L L' M := by
  subst h₁; subst h₂; exact r

omit [CliffordT K] in
theorem castPorts_adj {xs xs' ys ys' : Ports} (h₁ : xs = xs') (h₂ : ys = ys') (M : Mat K xs ys) :
    (Mat.castPorts h₁ h₂ M)† = Mat.castPorts h₂ h₁ (M†) := by
  subst h₁; subst h₂; rfl

theorem good_gate (q : QGate) {L : List Nat} {ys : Ports} (hL : L.Nodup)
    (h : ys.prod = 2 ^ L.length) : Good [FlatGate.mk q [] L] L L ys :=
  ⟨List.Perm.refl L, fun g hg => by
    rw [List.mem_singleton] at hg; subst hg; exact ⟨hL, fun _ hi => hi⟩, h⟩

/-- The `par` step, shared by both directions. -/
theorem par_step {xs ys us vs : Ports} {L A B : List Nat} {k : Nat} {G₁ G₂ : List FlatGate}
    {M₁ : Mat K xs ys} {M₂ : Mat K us vs} (hk : xs.prod = 2 ^ k) (hkL : k ≤ L.length)
    (hL : L.Nodup) (hP : (xs ++ us).prod = 2 ^ L.length)
    (ih₁ : (L.take k).Nodup → xs.prod = 2 ^ (L.take k).length →
      Good G₁ (L.take k) A ys ∧ Realizes G₁ (L.take k) A M₁)
    (ih₂ : (L.drop k).Nodup → us.prod = 2 ^ (L.drop k).length →
      Good G₂ (L.drop k) B vs ∧ Realizes G₂ (L.drop k) B M₂) :
    Good (G₁ ++ G₂) L (A ++ B) (ys ++ vs) ∧ Realizes (G₁ ++ G₂) L (A ++ B) (M₁ ⊗ₖ M₂) := by
  have hla : (L.take k).length = k := by rw [List.length_take]; omega
  have hlb : (L.drop k).length = L.length - k := List.length_drop
  have hus : us.prod = 2 ^ (L.drop k).length := by
    have : 2 ^ k * us.prod = 2 ^ k * 2 ^ (L.length - k) := by
      rw [← hk, ← List.prod_append, hP, hk, ← Nat.pow_add, Nat.add_sub_cancel' hkL]
    rw [hlb]
    exact Nat.eq_of_mul_eq_mul_left (Nat.two_pow_pos k) this
  have hxs : xs.prod = 2 ^ (L.take k).length := by rw [hla]; exact hk
  have hnd := List.nodup_append.mp (by rw [List.take_append_drop]; exact hL :
    (L.take k ++ L.drop k).Nodup)
  obtain ⟨g₁, r₁⟩ := ih₁ hnd.1 hxs
  obtain ⟨g₂, r₂⟩ := ih₂ hnd.2.1 hus
  have hg := good_par g₁ g₂
  have hr := realizes_par (fun i hi hi' => hnd.2.2 i hi i hi' rfl)
    (fun i hi => g₁.perm.mem_iff.mp hi) hus g₂.prod r₁ r₂
  rw [List.take_append_drop] at hg hr
  exact ⟨hg, hr⟩

/-- The `mux` step, shared by both directions. -/
theorem mux_step {xs ys : Ports} {L o₀ o₁ : List Nat} {q : Nat} {G₀ G₁ : List FlatGate}
    {M₀ M₁ : Mat K xs ys} (hq : L.getLast? = some q) (hL : L.Nodup)
    (hP : (xs ++ [2]).prod = 2 ^ L.length)
    (ih₀ : L.dropLast.Nodup → xs.prod = 2 ^ L.dropLast.length →
      Good G₀ L.dropLast o₀ ys ∧ Realizes G₀ L.dropLast o₀ M₀)
    (ih₁ : L.dropLast.Nodup → xs.prod = 2 ^ L.dropLast.length →
      Good G₁ L.dropLast o₁ ys ∧ Realizes G₁ L.dropLast o₁ M₁) :
    Good ((G₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++ G₁.map (FlatGate.addCtrl q true))
        L (o₁ ++ [q]) (ys ++ [2]) ∧
      Realizes ((G₀ ++ fixup o₀ o₁).map (FlatGate.addCtrl q false) ++
        G₁.map (FlatGate.addCtrl q true)) L (o₁ ++ [q]) (Mat.mux M₀ M₁) := by
  obtain ⟨a, rfl⟩ := List.getLast?_eq_some_iff.mp hq
  rw [List.dropLast_concat] at ih₀ ih₁
  have hnd := List.nodup_append.mp hL
  have hqa : q ∉ a := fun h => hnd.2.2 q h q List.mem_cons_self rfl
  have hxs : xs.prod = 2 ^ a.length := by
    rw [List.prod_append, List.length_append] at hP
    have : xs.prod * 2 = 2 ^ a.length * 2 := by
      rw [show ([2] : Ports).prod = 2 from rfl, show [q].length = 1 from rfl, Nat.pow_succ] at hP
      exact hP
    exact Nat.eq_of_mul_eq_mul_right (by decide) this
  obtain ⟨g₀, r₀⟩ := ih₀ hnd.1 hxs
  obtain ⟨g₁, r₁⟩ := ih₁ hnd.1 hxs
  exact ⟨good_mux hqa g₀ g₁, realizes_mux hqa hnd.1 g₀ g₁ r₀ r₁⟩

/-- **Main induction**: both directions of `lowerAux` are correct. -/
theorem lowerAux_spec {xs ys : Ports} (c : Circuit xs ys) :
    (∀ {L L' : List Nat} {G : List FlatGate}, lowerAux c false L = .ok (G, L') → L.Nodup →
        xs.prod = 2 ^ L.length → Good G L L' ys ∧ Realizes G L L' (c.denote : Mat K xs ys)) ∧
    (∀ {L L' : List Nat} {G : List FlatGate}, lowerAux c true L = .ok (G, L') → L.Nodup →
        ys.prod = 2 ^ L.length → Good G L L' xs ∧ Realizes G L L' ((c.denote : Mat K xs ys)†)) := by
  induction c with
  | id xs =>
    refine ⟨fun h _ hP => ?_, fun h _ hP => ?_⟩
    all_goals
      simp only [lowerAux, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨good_nil hP, ?_⟩
    · show Realizes [] _ _ (Mat.id xs : Mat K xs xs)
      rw [← Mat.ofFun_id]
      exact realizes_relabel _ (fun x => x) (fun x => x) (fun _ _ => Iff.rfl) (fun _ => rfl)
    · show Realizes [] _ _ ((Mat.id xs : Mat K xs xs)†)
      rw [Mat.adj_id, ← Mat.ofFun_id]
      exact realizes_relabel _ (fun x => x) (fun x => x) (fun _ _ => Iff.rfl) (fun _ => rfl)
  | gate g =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    all_goals
      simp only [lowerAux] at h
      split at h
      · cases h
      rename_i q hq
      have e := QGate.toGate_ofGate? hq
      subst e
      split at h
      rotate_left
      · cases h
      rename_i hlen
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
    · refine ⟨good_gate _ hL hP, ?_⟩
      have r := realizes_gate (K := K) q hL hlen
      rw [QGate.mat_eq] at r
      exact realizes_uncast _ _ r
    · refine ⟨good_gate _ hL hP, ?_⟩
      have r := realizes_gate_adj (K := K) q hL hlen
      rw [QGate.mat_eq, castPorts_adj] at r
      exact realizes_uncast _ _ r
  | bswap xs ys =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    all_goals
      simp only [lowerAux, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      rename_i k hk
      split at h
      rotate_left
      · cases h
      rename_i hkL
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
    · exact realizes_bswap xs ys (portBits_spec hk) hkL hL hP
    · show _ ∧ Realizes _ _ _ ((Mat.bswapMat xs ys : Mat K _ _)†)
      rw [Mat.adj_bswapMat]
      exact realizes_bswap ys xs (portBits_spec hk) hkL hL hP
  | regroup xs ys hxy =>
    refine ⟨fun h _ hP => ?_, fun h _ hP => ?_⟩
    all_goals
      simp only [lowerAux, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
    · exact ⟨good_nil (hxy.symm.trans hP),
        realizes_relabel _ _ _ (Basis.regroup_iff hxy) (flat_regroup hxy.symm)⟩
    · refine ⟨good_nil (hxy.trans hP), ?_⟩
      show Realizes [] _ _ ((Mat.regroupMat xs ys hxy : Mat K xs ys)†)
      unfold Mat.regroupMat
      rw [Mat.adj_ofFun _ _ (Basis.regroup_iff hxy)]
      exact realizes_relabel _ _ _ (Basis.regroup_iff hxy.symm) (flat_regroup hxy)
  | comp c₁ c₂ ih₁ ih₂ =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    · simp only [lowerAux, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      rename_i G₁ M h₁
      split at h
      · cases h
      rename_i G₂ O h₂
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨g₁, r₁⟩ := ih₁.1 h₁ hL hP
      obtain ⟨g₂, r₂⟩ := ih₂.1 h₂ (g₁.perm.nodup_iff.mpr hL) g₁.prod
      exact ⟨good_comp g₁ g₂, realizes_comp r₁ r₂⟩
    · simp only [lowerAux, ↓reduceIte] at h
      split at h
      · cases h
      rename_i G₂ M h₂
      split at h
      · cases h
      rename_i G₁ O h₁
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨g₂, r₂⟩ := ih₂.2 h₂ hL hP
      obtain ⟨g₁, r₁⟩ := ih₁.2 h₁ (g₂.perm.nodup_iff.mpr hL) g₂.prod
      refine ⟨good_comp g₂ g₁, ?_⟩
      show Realizes _ _ _ ((c₂.denote ⬝ c₁.denote : Mat K _ _)†)
      rw [Mat.adj_mul]
      exact realizes_comp r₂ r₁
  | par c₁ c₂ ih₁ ih₂ =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    all_goals
      simp only [lowerAux, Bool.false_eq_true, ↓reduceIte] at h
      split at h
      · cases h
      rename_i k hk
      split at h
      rotate_left
      · cases h
      rename_i hkL
      split at h
      · cases h
      rename_i G₁ A h₁
      split at h
      · cases h
      rename_i G₂ B h₂
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
    · exact par_step (portBits_spec hk) hkL hL hP (fun a b => ih₁.1 h₁ a b)
        (fun a b => ih₂.1 h₂ a b)
    · show _ ∧ Realizes _ _ _ ((c₁.denote ⊗ₖ c₂.denote : Mat K _ _)†)
      rw [Mat.adj_kron]
      exact par_step (portBits_spec hk) hkL hL hP (fun a b => ih₁.2 h₁ a b)
        (fun a b => ih₂.2 h₂ a b)
  | mux c₀ c₁ ih₀ ih₁ =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    all_goals
      simp only [lowerAux] at h
      split at h
      · cases h
      rename_i q hq
      split at h
      · cases h
      rename_i G₀ o₀ h₀
      split at h
      · cases h
      rename_i G₁ o₁ h₁
      simp only [Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
    · exact mux_step hq hL hP (fun a b => ih₀.1 h₀ a b) (fun a b => ih₁.1 h₁ a b)
    · show _ ∧ Realizes _ _ _ ((Mat.mux c₀.denote c₁.denote : Mat K _ _)†)
      rw [Mat.adj_mux]
      exact mux_step hq hL hP (fun a b => ih₀.2 h₀ a b) (fun a b => ih₁.2 h₁ a b)
  | adjoint c ih =>
    refine ⟨fun h hL hP => ?_, fun h hL hP => ?_⟩
    · simp only [lowerAux, Bool.not_false] at h
      exact ih.2 h hL hP
    · simp only [lowerAux, Bool.not_true] at h
      show _ ∧ Realizes _ _ _ ((c.denote : Mat K _ _)††)
      rw [Mat.adj_adj]
      exact ih.1 h hL hP

end Spec

/-! ## Headline theorems -/

section Headline
variable {K : Type} [Scalar K] [CliffordT K]

/-- Unfolding `lower`: the invariant holds for the whole circuit on the layout `0 … n-1`. -/
theorem lower_spec {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit} (h : lower c = .ok f) :
    f.inputs = List.range f.nQubits ∧ f.inDims = xs ∧ f.outDims = ys ∧
      xs.prod = 2 ^ f.nQubits ∧ Good f.gates f.inputs f.outputs ys ∧
      Realizes f.gates f.inputs f.outputs (c.denote : Mat K xs ys) := by
  simp only [lower] at h
  split at h
  · cases h
  rename_i n hn
  split at h
  · cases h
  split at h
  · cases h
  rename_i gs out hl
  simp only [Except.ok.injEq] at h
  subst h
  have hP : xs.prod = 2 ^ (List.range n).length := by
    rw [List.length_range]; exact portBits_spec hn
  exact ⟨rfl, rfl, rfl, portBits_spec hn, (lowerAux_spec c).1 hl List.nodup_range hP⟩

/-- **T5 (flat lowering), action form.**  If `lower c = .ok f`, then for every amplitude
function `ψ` on all qubits (arbitrary spectator qubits, arbitrary entanglement), every
configuration `σ` of the qubits outside the layouts and every output basis state `y`:
`(f ψ)(σ[outputs := y]) = Σₓ ⟨y|⟦c⟧|x⟩ · ψ(σ[inputs := x])`. -/
theorem lower_run {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit} (h : lower c = .ok f)
    (ψ : Cfg → K) (σ : Cfg) (y : Basis ys) :
    f.run ψ (writeN f.outputs (Basis.flat y) σ) =
      bsum xs (fun x => (c.denote : Mat K xs ys) y x * ψ (writeN f.inputs (Basis.flat x) σ)) :=
  (lower_spec h).2.2.2.2.2 ψ σ y

/-- **T5, layout.**  The inputs are the qubits `0 … n-1`, the outputs a permutation of them,
the wire dimensions multiply to `2ⁿ`, and every gate acts on distinct qubits `< n`. -/
theorem lower_layout {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit}
    (h : lower c = .ok f) :
    f.inputs = List.range f.nQubits ∧ f.outputs.Perm (List.range f.nQubits) ∧
      f.inDims = xs ∧ f.outDims = ys ∧ xs.prod = 2 ^ f.nQubits ∧ ys.prod = 2 ^ f.nQubits ∧
      ∀ g ∈ f.gates, g.support.Nodup ∧ ∀ i ∈ g.support, i < f.nQubits := by
  obtain ⟨hin, hxd, hyd, hxs, hg, -⟩ := lower_spec (K := QOmega) h
  rw [hin] at hg
  refine ⟨hin, hg.perm, hxd, hyd, hxs, ?_, fun g hgm =>
    ⟨(hg.wf g hgm).1, fun i hi => List.mem_range.mp ((hg.wf g hgm).2 i hi)⟩⟩
  rw [hg.prod, hg.perm.length_eq, List.length_range]

theorem cfgOf_place {ys : Ports} {n : Nat} {L : List Nat} (hL : ∀ i ∈ L, i < n) (y : Basis ys) :
    FlatCircuit.cfgOf n (FlatCircuit.place n L y) = writeN L (Basis.flat y) FlatCircuit.cfg0 :=
  writeN_readQ n List.nodup_range List.length_range _ _ fun _ hi =>
    writeN_not_mem _ _ fun hiL => hi (List.mem_range.mpr (hL _ hiL))

/-- On the standard layout, `place` is the regrouping of a register into qubits. -/
theorem place_range {xs : Ports} {n : Nat} (hx : xs.prod = 2 ^ n) (x : Basis xs) :
    FlatCircuit.place n (List.range n) x = Basis.regroup (hx.trans (prod_qubits n).symm) x := by
  unfold FlatCircuit.place
  rw [← flat_regroup (hx.trans (prod_qubits n).symm) x]
  exact readQ_writeN n List.nodup_range List.length_range _ _

/-- The inverse of `place` (for a layout that is a permutation of `0 … n-1`). -/
def FlatCircuit.unplace {ys : Ports} (n : Nat) (L : List Nat) (h : (qubits n).prod = ys.prod)
    (b : Basis (qubits n)) : Basis ys :=
  Basis.regroup h (readQ n L (FlatCircuit.cfgOf n b))

/-- `place` is a bijection between basis states of the wires and of the `n` qubits. -/
theorem place_iff {ys : Ports} {n : Nat} {L : List Nat} (hL : L.Perm (List.range n))
    (hy : ys.prod = 2 ^ n) (y : Basis ys) (b : Basis (qubits n)) :
    FlatCircuit.place n L y = b ↔
      y = FlatCircuit.unplace n L ((prod_qubits n).trans hy.symm) b := by
  have hnd : L.Nodup := hL.nodup_iff.mpr List.nodup_range
  have hlen : L.length = n := by rw [hL.length_eq, List.length_range]
  have hsub : ∀ i ∈ L, i < n := fun i hi => List.mem_range.mp (hL.mem_iff.mp hi)
  have h' : ys.prod = (qubits n).prod := hy.trans (prod_qubits n).symm
  constructor
  · rintro rfl
    unfold FlatCircuit.unplace
    rw [cfgOf_place hsub, ← flat_regroup h' y, readQ_writeN n hnd hlen]
    exact (Basis.regroup_symm h' y).symm
  · rintro rfl
    unfold FlatCircuit.unplace FlatCircuit.place
    have e : writeN L (Basis.flat (readQ n L (FlatCircuit.cfgOf n b))) FlatCircuit.cfg0 =
        FlatCircuit.cfgOf n b :=
      writeN_readQ n hnd hlen _ _ fun _ hi => writeN_not_mem _ _ fun hr => hi (hL.mem_iff.mpr hr)
    rw [flat_regroup, e]
    exact readQ_writeN n List.nodup_range List.length_range b _

/-- **T5 (flat lowering), matrix entries.**  If `lower c = .ok f`, the `2ⁿ × 2ⁿ` matrix of the
flat circuit, between the basis states that carry `y` on the output layout and `x` on the input
layout, is the entry `⟨y|⟦c⟧|x⟩` of the structured semantics. -/
theorem lower_denote {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit} (h : lower c = .ok f)
    (y : Basis ys) (x : Basis xs) :
    (f.denote : Mat K _ _) (FlatCircuit.place f.nQubits f.outputs y)
      (FlatCircuit.place f.nQubits f.inputs x) = (c.denote : Mat K xs ys) y x := by
  obtain ⟨hin, hperm, -, -, hxs, -, -⟩ := lower_layout h
  have hsub : ∀ i ∈ f.outputs, i < f.nQubits := fun i hi =>
    List.mem_range.mp (hperm.mem_iff.mp hi)
  have hinj : ∀ x' : Basis xs, FlatCircuit.place f.nQubits f.inputs x' =
      FlatCircuit.place f.nQubits f.inputs x ↔ x' = x := by
    intro x'
    rw [hin, place_range hxs, place_range hxs, Basis.regroup_iff, Basis.regroup_symm]
  unfold FlatCircuit.denote
  rw [cfgOf_place hsub]
  refine (lower_run h _ _ y).trans ?_
  show bsum xs (fun x' => _ * (if FlatCircuit.place f.nQubits f.inputs x' =
    FlatCircuit.place f.nQubits f.inputs x then 1 else 0)) = _
  have e : ∀ x' : Basis xs, (c.denote : Mat K xs ys) y x' * (if FlatCircuit.place f.nQubits
      f.inputs x' = FlatCircuit.place f.nQubits f.inputs x then 1 else 0) =
      if x' = x then (c.denote : Mat K xs ys) y x' else 0 := by
    intro x'
    by_cases hx' : x' = x
    · simp [hx']
    · have hne : ¬ FlatCircuit.place f.nQubits f.inputs x' =
          FlatCircuit.place f.nQubits f.inputs x := fun e => hx' ((hinj x').mp e)
      simp [hx', hne]
  simp only [e, bsum_ite_eq]

/-- **T5 (flat lowering), matrix form.**  If `lower c = .ok f`, then
`⟦f⟧ = P_out ⬝ ⟦c⟧ ⬝ P_in†`, where `P_in`, `P_out` are the permutation matrices placing the
input and output wires on their qubits: the flat circuit is the structured one up to the
qubit relabelling. -/
theorem lower_denote_eq {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit}
    (h : lower c = .ok f) :
    (f.denote : Mat K _ _) = Mat.ofFun (FlatCircuit.place f.nQubits f.outputs) ⬝
      ((c.denote : Mat K xs ys) ⬝ (Mat.ofFun (FlatCircuit.place f.nQubits f.inputs))†) := by
  obtain ⟨hin, hperm, -, -, hxs, hys, -⟩ := lower_layout h
  have hinP : f.inputs.Perm (List.range f.nQubits) := hin ▸ List.Perm.refl _
  have ho := place_iff (ys := ys) hperm hys
  have hi := place_iff (ys := xs) hinP hxs
  rw [Mat.adj_ofFun _ _ hi]
  ext b a
  rw [Mat.ofFun_mul_apply _ _ ho, Mat.mul_ofFun_apply]
  conv => lhs; rw [← (ho _ b).mpr rfl, ← (hi _ a).mpr rfl]
  exact lower_denote h _ _

/-- `lower_denote` with the placed basis states named (avoids dependent rewriting). -/
theorem lower_denote_of_place {xs ys : Ports} {c : Circuit xs ys} {f : FlatCircuit}
    (h : lower c = .ok f) (y : Basis ys) (x : Basis xs) (b a : Basis (qubits f.nQubits))
    (hb : FlatCircuit.place f.nQubits f.outputs y = b)
    (ha : FlatCircuit.place f.nQubits f.inputs x = a) :
    (f.denote : Mat K _ _) b a = (c.denote : Mat K xs ys) y x := by
  subst hb; subst ha; exact lower_denote h y x

/-- Two circuits with the same lowering have the same matrix. -/
theorem lower_denote_congr {xs ys : Ports} {c₁ c₂ : Circuit xs ys} {f : FlatCircuit}
    (h₁ : lower c₁ = .ok f) (h₂ : lower c₂ = .ok f) :
    (c₁.denote : Mat K xs ys) = c₂.denote := by
  ext y x
  rw [← lower_denote h₁, lower_denote h₂]

/-- **Equivalence certificates.**  If the executable check `sameLowering c₁ c₂` succeeds, the
two circuits have equal matrices over **every** scalar type. -/
theorem denote_eq_of_sameLowering {xs ys : Ports} {c₁ c₂ : Circuit xs ys}
    (h : sameLowering c₁ c₂ = true) : (c₁.denote : Mat K xs ys) = c₂.denote := by
  unfold sameLowering at h
  split at h
  · rename_i f₁ f₂ h₁ h₂
    have e : f₁ = f₂ := of_decide_eq_true h
    subst e
    exact lower_denote_congr h₁ h₂
  · cases h

end Headline

/-! ## Sanity checks -/

/-- `mux X H` (control last) lowers to `negctrl X; ctrl H` on the identity layout. -/
def muxXHFlat : FlatCircuit :=
  { nQubits := 2, gates := [⟨.x, [(1, false)], [0]⟩, ⟨.h, [(1, true)], [0]⟩],
    inputs := [0, 1], outputs := [0, 1], inDims := [2, 2], outDims := [2, 2] }

theorem lower_muxXH : lower (Circuit.mux (.gate .x) (.gate .h)) = .ok muxXHFlat := by rfl

/-- Over `ℚ(ζ₈)`, the flat semantics of `muxXHFlat` is the structured matrix (identity
layout, so no relabelling): an independent kernel check of the two semantics. -/
theorem muxXHFlat_denote :
    (muxXHFlat.denote : Mat QOmega (qubits 2) (qubits 2)) =
      (Circuit.mux (.gate .x) (.gate .h)).denote :=
  @of_decide_eq_true _ (Mat.decEqMat _ _) (by decide +kernel)

/-- The closure macro on `SWAP ; (I ⊗ H)` lowers to three uncontrolled gates: the internal
SWAPs of the macro are free relabellings. -/
def closeHFlat : FlatCircuit :=
  { nQubits := 3, gates := [⟨.h, [], [1]⟩, ⟨.h, [], [1]⟩, ⟨.h, [], [0]⟩],
    inputs := [0, 1, 2], outputs := [0, 1, 2], inDims := [2, 2, 2], outDims := [2, 2, 2] }

theorem lower_closeH :
    lower (Circuit.closeFirst (Circuit.swapThen (w := 2) (Circuit.gate .h))) = .ok closeHFlat := by
  rfl

/-- For **every** scalar type, the three flat gates of `closeHFlat` denote `H ⊗ I_s ⊗ I_t`:
Lemma 1 (`Circuit.closeFirst_swapThen`) transported along the verified lowering. -/
theorem closeHFlat_denote {K : Type} [Scalar K] [CliffordT K] :
    (closeHFlat.denote : Mat K (qubits 3) (qubits 3)) =
      (Gate.h.mat ⊗ₖ Mat.id [2, 2] : Mat K ([2] ++ [2, 2]) ([2] ++ [2, 2])) := by
  ext b a
  refine (lower_denote_of_place (K := K) lower_closeH b a b a ?_ ?_).trans ?_
  · exact (place_range (prod_qubits 3) b).trans (Basis.regroup_self _ b)
  · exact (place_range (prod_qubits 3) a).trans (Basis.regroup_self _ a)
  · rw [Circuit.closeFirst_swapThen]; rfl

end Qif
