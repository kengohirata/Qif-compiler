import Qif.OpSem.ControlledTerm
import QifProof.OpSem.QuantumClassical
import QifProof.Semantics.Pure
import QifProof.Sim
import QifProof.Test.Switch

/-!
# Soundness and adequacy for controlled-context term reduction (`QifProof/OpSem/ControlledTerm.lean`)

Formalizes the small-step semantics `CtrlStep` over pure dilated configurations
`⟨|ψ⟩, M⟩` on an `N`-qubit quantum register and `S` sinks, proving:

1. **Subject Reduction (`ctrlStep_preserves_typing`)**: linear variable, register-wire,
   and sink typing `HasCType` is preserved by every `CtrlStep` transition.
2. **Soundness (`ctrlStep_sound`, `ctrlStar_sound`)**: every `CtrlStep` (and multi-step
   `CtrlStar`) transition preserves the ideal configuration amplitude tensor `semConfig`.
3. **Sparse Execution & Higher-Order SWITCH Verification (`stepCtrlTerm?_sound`,
   `switchOpSem_choi_eq`, `switchOpSem_plus_eq`, `switchOpSem_agrees_with_compileQ`)**:
   the executable reducer `stepCtrlTerm?` simulates `CtrlStar`, and reduces the dilated
   higher-order Z/X dephaser SWITCH (`switchCTerm`) to normal form matching
   `Examples.switchChoi`, `P(+) = 3/4`, and `compileQ`.
-/

namespace Qif
namespace OpSem
namespace Ctrl

open scoped Mat
open Basis (split append)

/-! ## Qubit-wire access, update, gather/scatter, and flat-index correspondence -/

section WireOps

/-- Update bit `q` in `Basis (qs n)` (no-op if `q ≥ n`). -/
def qSet : {n : Nat} → Nat → Fin 2 → Basis (qs n) → Basis (qs n)
  | 0, _, _, () => ()
  | _ + 1, 0, b', (_, bs) => (b', bs)
  | _ + 1, q + 1, b', (b, bs) => (b, qSet q b' bs)

theorem qRead_qSet_same : {n q : Nat} → (hq : q < n) → (b : Fin 2) → (x : Basis (qs n)) →
    qRead q (qSet q b x) = b
  | 0, _, hq, _, _ => absurd hq (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, (_, _) => rfl
  | _ + 1, _ + 1, hq, b, (_, bs) => qRead_qSet_same (Nat.lt_of_succ_lt_succ hq) b bs

theorem qRead_qSet_ne : {n q r : Nat} → (hne : r ≠ q) → (b : Fin 2) → (x : Basis (qs n)) →
    qRead r (qSet q b x) = qRead r x
  | 0, _, _, _, _, () => rfl
  | _ + 1, 0, 0, hne, _, _ => absurd rfl hne
  | _ + 1, 0, _ + 1, _, _, (_, _) => rfl
  | _ + 1, _ + 1, 0, _, _, (_, _) => rfl
  | _ + 1, _ + 1, _ + 1, hne, b, (_, bs) =>
    qRead_qSet_ne (fun h => hne (congrArg Nat.succ h)) b bs

/-- Gather bits at `ws` into `Basis (qs ws.length)`. -/
def gatherWires {N : Nat} : (ws : List (Fin N)) → Basis (qs N) → Basis (qs ws.length)
  | [], _ => ()
  | q :: ws, x => (qRead q.val x, gatherWires ws x)

/-- Scatter bits `v : Basis (qs ws.length)` into positions `ws` of `x`. -/
def scatterWires {N : Nat} : (ws : List (Fin N)) → Basis (qs ws.length) → Basis (qs N) → Basis (qs N)
  | [], _, x => x
  | q :: ws, (b, v), x => scatterWires ws v (qSet q.val b x)

theorem qRead_scatterWires_not_mem {N : Nat} :
    (ws : List (Fin N)) → (v : Basis (qs ws.length)) → (x : Basis (qs N)) →
    {r : Fin N} → r ∉ ws → qRead r.val (scatterWires ws v x) = qRead r.val x
  | [], _, _, _, _ => rfl
  | q :: ws, (b, v), x, r, hr => by
    simp only [List.mem_cons, not_or] at hr
    rw [scatterWires, qRead_scatterWires_not_mem ws v _ hr.2]
    exact qRead_qSet_ne (fun h => hr.1 (Fin.ext h)) b x

theorem gatherWires_congr {N : Nat} :
    (ws : List (Fin N)) → {x y : Basis (qs N)} →
    (∀ q ∈ ws, qRead q.val x = qRead q.val y) → gatherWires ws x = gatherWires ws y
  | [], _, _, _ => rfl
  | q :: ws, x, y, h => by
    simp only [gatherWires]
    have hq := h q (List.mem_cons_self ..)
    have hws := gatherWires_congr ws (fun r hr => h r (List.mem_cons_of_mem q hr))
    rw [hq, hws]

theorem gatherWires_scatterWires {N : Nat} :
    (ws : List (Fin N)) → ws.Nodup → (v : Basis (qs ws.length)) → (x : Basis (qs N)) →
    gatherWires ws (scatterWires ws v x) = v
  | [], _, (), _ => rfl
  | q :: ws, hnd, (b, v), x => by
    obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
    simp only [scatterWires, gatherWires]
    have h1 : qRead q.val (scatterWires ws v (qSet q.val b x)) = b := by
      rw [qRead_scatterWires_not_mem ws v _ hqnot, qRead_qSet_same q.isLt]
    have h2 : gatherWires ws (scatterWires ws v (qSet q.val b x)) = v :=
      gatherWires_scatterWires ws hnd' v (qSet q.val b x)
    rw [h1, h2]

theorem scatterWires_gatherWires {N : Nat} :
    (ws : List (Fin N)) → (x : Basis (qs N)) →
    scatterWires ws (gatherWires ws x) x = x
  | [], _ => rfl
  | q :: ws, x => by
    simp only [gatherWires, scatterWires]
    have hq : qSet q.val (qRead q.val x) x = x := by
      apply qRead_ext
      intro r
      by_cases hr : r = q
      · subst hr; exact qRead_qSet_same r.isLt _ x
      · exact qRead_qSet_ne (fun h => hr (Fin.ext h)) _ x
    rw [hq, scatterWires_gatherWires ws x]

theorem scatterWires_unique {N : Nat} {ws : List (Fin N)} (hnd : ws.Nodup)
    {y x : Basis (qs N)} {v : Basis (qs ws.length)}
    (hout : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x)
    (hin : gatherWires ws y = v) : y = scatterWires ws v x := by
  subst hin
  apply qRead_ext
  intro r
  by_cases hr : r ∈ ws
  · clear hout
    induction ws generalizing x y with
    | nil => simp at hr
    | cons q ws' ih =>
      obtain ⟨hqnot, hnd'⟩ := List.nodup_cons.mp hnd
      simp only [gatherWires, scatterWires]
      rcases List.mem_cons.mp hr with rfl | hr'
      · rw [qRead_scatterWires_not_mem ws' _ _ hqnot, qRead_qSet_same r.isLt]
      · exact ih hnd' hr'
  · rw [qRead_scatterWires_not_mem ws _ _ hr]
    exact hout r hr

theorem scatterWires_inj {N : Nat} {ws : List (Fin N)} (hnd : ws.Nodup)
    {v₁ v₂ : Basis (qs ws.length)} {x : Basis (qs N)} :
    scatterWires ws v₁ x = scatterWires ws v₂ x ↔ v₁ = v₂ := by
  constructor
  · intro h
    have := congrArg (gatherWires ws) h
    simpa [gatherWires_scatterWires ws hnd] using this
  · rintro rfl; rfl

theorem qs_prod (n : Nat) : (qs n).prod = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    show 2 * (qs n).prod = 2 ^ (n + 1)
    rw [ih, Nat.pow_succ, Nat.mul_comm]

theorem flat_qs_lt {n : Nat} (x : Basis (qs n)) : Basis.flat x < 2 ^ n := by
  rw [← qs_prod n]; exact Basis.flat_lt x

theorem flatBit_flat : ∀ {N : Nat} (q : Fin N) (x : Basis (qs N)),
    flatBit N q (Basis.flat x) = (qRead q.val x).val
  | 0, q, _ => Fin.elim0 q
  | n + 1, ⟨0, _⟩, (b, xs) => by
    unfold flatBit qRead
    show (Basis.flat (xs := 2 :: qs n) (b, xs) / 2 ^ (n + 1 - 1 - 0)) % 2 = b.val
    rw [Basis.flat, qs_prod n]
    have hlt := flat_qs_lt xs
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hexp : n + 1 - 1 - 0 = n := by omega
    rw [hexp, Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
      Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
  | n + 1, ⟨k + 1, hk⟩, (b, xs) => by
    have hlt := Nat.lt_of_succ_lt_succ hk
    have ih := flatBit_flat ⟨k, hlt⟩ xs
    unfold flatBit at ih ⊢
    unfold qRead
    rw [← ih, Basis.flat, qs_prod n]
    have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
    rw [hexp]
    let pow := 2 ^ (n - 1 - k)
    have hpow_pos : 0 < pow := Nat.pow_pos (by decide)
    have hpow : 2 ^ n = pow * (2 * 2 ^ k) := by
      have hsum : (n - 1 - k) + (1 + k) = n := by omega
      calc 2 ^ n = 2 ^ (n - 1 - k) * 2 ^ (1 + k) := by rw [← Nat.pow_add, hsum]
        _ = pow * (2 * 2 ^ k) := by rw [Nat.pow_add, Nat.pow_one]
    rw [hpow, Nat.mul_assoc pow (2 * 2 ^ k), Nat.add_comm,
      Nat.add_mul_div_left _ _ hpow_pos, Nat.add_mod, Nat.mul_assoc 2 (2 ^ k),
      Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]

theorem setFlatBit_flat : ∀ {N : Nat} (q : Fin N) (b : Fin 2) (x : Basis (qs N)),
    setFlatBit N q b.val (Basis.flat x) = Basis.flat (qSet q.val b x)
  | 0, q, _, _ => Fin.elim0 q
  | n + 1, ⟨0, _⟩, b, (a, xs) => by
    unfold setFlatBit qSet
    dsimp only
    rw [Basis.flat, Basis.flat, qs_prod n]
    have hlt := flat_qs_lt xs
    have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
    have hexp : n + 1 - 1 - 0 = n := by omega
    rw [hexp]
    have hcur : (2 ^ n * a.val + Basis.flat xs) / 2 ^ n % 2 = a.val := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
    rw [hcur]
    rw [Nat.mul_comm (2 ^ n) a.val, Nat.mul_comm (2 ^ n) b.val]
    have hmul : a.val * 2 ^ n ≤ a.val * 2 ^ n + Basis.flat xs := Nat.le_add_right _ _
    rw [Nat.add_sub_cancel_left]
    omega
  | n + 1, ⟨k + 1, hk⟩, b, (a, xs) => by
    have hlt := Nat.lt_of_succ_lt_succ hk
    have ih := setFlatBit_flat ⟨k, hlt⟩ b xs
    unfold setFlatBit at ih ⊢
    dsimp only at ih ⊢
    unfold qSet
    rw [Basis.flat, Basis.flat, qs_prod n, ← ih]
    have hexp : n + 1 - 1 - (k + 1) = n - 1 - k := by omega
    rw [hexp]
    let pow := 2 ^ (n - 1 - k)
    have hpow_pos : 0 < pow := Nat.pow_pos (by decide)
    have hdiv : 2 ^ n = pow * (2 * 2 ^ k) := by
      have hsum : (n - 1 - k) + (1 + k) = n := by omega
      calc 2 ^ n = 2 ^ (n - 1 - k) * 2 ^ (1 + k) := by rw [← Nat.pow_add, hsum]
        _ = pow * (2 * 2 ^ k) := by rw [Nat.pow_add, Nat.pow_one]
    have hcur : (2 ^ n * a.val + Basis.flat xs) / pow % 2 = (Basis.flat xs / pow) % 2 := by
      rw [hdiv, Nat.mul_assoc pow (2 * 2 ^ k), Nat.add_comm,
        Nat.add_mul_div_left _ _ hpow_pos, Nat.add_mod, Nat.mul_assoc 2 (2 ^ k),
        Nat.mul_mod_right, Nat.add_zero, Nat.mod_mod]
    change 2 ^ n * a.val + Basis.flat xs -
      (2 ^ n * a.val + Basis.flat xs) / pow % 2 * pow + b.val * pow =
      2 ^ n * a.val + (Basis.flat xs - (Basis.flat xs / pow) % 2 * pow + b.val * pow)
    rw [hcur]
    have hle : (Basis.flat xs / pow) % 2 * pow ≤ Basis.flat xs := by
      by_cases h0 : (Basis.flat xs / pow) % 2 = 0
      · simp [h0]
      · have h1 : (Basis.flat xs / pow) % 2 = 1 := by omega
        have hle1 : pow ≤ Basis.flat xs := by
          by_cases hlt : Basis.flat xs < pow
          · have hd : Basis.flat xs / pow = 0 := Nat.div_eq_of_lt hlt
            simp [hd] at h1
          · exact Nat.le_of_not_lt hlt
        simpa [h1] using hle1
    omega

theorem gatherFlat_flat {N : Nat} : (ws : List (Fin N)) → (x : Basis (qs N)) →
    gatherFlat N ws (Basis.flat x) = Basis.flat (gatherWires ws x)
  | [], _ => rfl
  | q :: ws, x => by
    simp only [gatherFlat, gatherWires, Basis.flat, qs_prod, flatBit_flat, gatherFlat_flat ws x]
    rw [Nat.mul_comm]

theorem scatterFlat_flat {N : Nat} : (ws : List (Fin N)) → (v : Basis (qs ws.length)) →
    (x : Basis (qs N)) →
    scatterFlat N ws (Basis.flat v) (Basis.flat x) = Basis.flat (scatterWires ws v x)
  | [], (), _ => rfl
  | q :: ws, (b, v), x => by
    simp only [scatterFlat, scatterWires, Basis.flat, qs_prod]
    have hlt := flat_qs_lt v
    have hpos : 0 < 2 ^ ws.length := Nat.pow_pos (by decide)
    have hbit : (2 ^ ws.length * b.val + Basis.flat v) / 2 ^ ws.length % 2 = b.val := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_div_right _ _ hpos,
        Nat.div_eq_of_lt hlt, Nat.zero_add, Nat.mod_eq_of_lt b.isLt]
    have hrem : (2 ^ ws.length * b.val + Basis.flat v) % 2 ^ ws.length = Basis.flat v := by
      rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt]
    rw [hbit, hrem, setFlatBit_flat, scatterFlat_flat ws v]

theorem qTupleTy_ports_true : (k : Nat) → (qTupleTy k).ports true = qs k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show Q.ports true ++ (qTupleTy (k + 1)).ports true = 2 :: qs (k + 1)
    rw [qTupleTy_ports_true (k + 1)]
    rfl

theorem qTupleTy_ports_false : (k : Nat) → (qTupleTy k).ports false = []
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    show Q.ports false ++ (qTupleTy (k + 1)).ports false = []
    rw [qTupleTy_ports_false (k + 1)]
    rfl

theorem nodupWires_eq_true_iff {N : Nat} : ∀ {ws : List (Fin N)},
    nodupWires ws = true ↔ ws.Nodup
  | [] => by simp [nodupWires]
  | q :: qs => by
    simp only [nodupWires, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not, List.nodup_cons, nodupWires_eq_true_iff]

theorem isPermBool_perm {N : Nat} : ∀ {ws₀ ws₁ : List (Fin N)},
    isPermBool ws₀ ws₁ = true → List.Perm ws₀ ws₁
  | [], ys, h => by
    cases ys with
    | nil => exact .nil
    | cons _ _ => simp [isPermBool] at h
  | x :: xs, ys, h => by
    simp only [isPermBool, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq] at h
    have ih := isPermBool_perm h.2
    have hsplit := List.perm_cons_erase h.1
    exact (List.Perm.cons x ih).trans hsplit.symm

theorem ctrlDisjointBool_eq_true_iff {N : Nat} {c : List (Fin N × Bool)} {ws : List (Fin N)} :
    ctrlDisjointBool c ws = true ↔ ∀ qb ∈ c, qb.1 ∉ ws := by
  simp [ctrlDisjointBool, List.all_eq_true, List.contains_eq_mem]

end WireOps

/-! ## Controlled physical operators on `N` register qubits -/

section CtrlOperators

/-- Check whether every branch condition `(q, b) ∈ c` holds in basis state `x`. -/
def ctrlSatisfied (N : Nat) : List (Fin N × Bool) → Basis (qs N) → Bool
  | [], _ => true
  | (q, b) :: rest, x => ((qRead q.val x).val == if b then 1 else 0) && ctrlSatisfied N rest x

theorem ctrlSatisfied_eq_ctrlMatchFlat {N : Nat} (c : List (Fin N × Bool)) (x : Basis (qs N)) :
    ctrlMatchFlat N c (Basis.flat x) = ctrlSatisfied N c x := by
  induction c with
  | nil => rfl
  | cons qb rest ih =>
    cases qb with | mk q b =>
    unfold ctrlMatchFlat
    rw [List.all_cons]
    dsimp only
    rw [flatBit_flat]
    change (_ == _ && ctrlMatchFlat N rest (Basis.flat x)) = _
    rw [ih]
    rfl

theorem ctrlSatisfied_congr {N : Nat} : (c : List (Fin N × Bool)) → {x y : Basis (qs N)} →
    (∀ qb ∈ c, qRead qb.1.val x = qRead qb.1.val y) →
    ctrlSatisfied N c x = ctrlSatisfied N c y
  | [], _, _, _ => rfl
  | (q, b) :: rest, x, y, h => by
    simp only [ctrlSatisfied]
    have hq := h (q, b) (List.mem_cons_self ..)
    have hr := ctrlSatisfied_congr rest (fun qb hqb => h qb (List.mem_cons_of_mem _ hqb))
    rw [hq, hr]

theorem ctrlSatisfied_perm {N : Nat} {c₁ c₂ : List (Fin N × Bool)} (hp : List.Perm c₁ c₂)
    (x : Basis (qs N)) : ctrlSatisfied N c₁ x = ctrlSatisfied N c₂ x := by
  induction hp with
  | nil => rfl
  | cons a _ ih =>
    cases a with
    | mk q b => simp only [ctrlSatisfied, ih]
  | swap a₁ a₂ l =>
    cases a₁ with | mk q₁ b₁ =>
    cases a₂ with | mk q₂ b₂ =>
    simp only [ctrlSatisfied, Bool.and_left_comm]
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem ctrlSatisfied_append {N : Nat} (c₁ c₂ : List (Fin N × Bool)) (x : Basis (qs N)) :
    ctrlSatisfied N (c₁ ++ c₂) x = (ctrlSatisfied N c₁ x && ctrlSatisfied N c₂ x) := by
  induction c₁ with
  | nil => simp [ctrlSatisfied]
  | cons qb rest ih =>
    cases qb with | mk q b =>
    simp only [List.cons_append, ctrlSatisfied, ih, Bool.and_assoc]

/-- Controlled extension of an operator `U` on `N` qubits under branch control `c`. -/
def ctrlMat {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    (c : List (Fin N × Bool)) (U : Mat K (qs N) (qs N)) : Mat K (qs N) (qs N) :=
  fun y x => if ctrlSatisfied N c x then U y x else if y = x then 1 else 0

/-- Embed an interpreted circuit `cir : Circ k` on distinct register wires `ws`. -/
def circGateMat {K : Type} [Scalar K] [GateInterp K] {N : Nat}
    (ws : List (Fin N)) {k : Nat} (cir : Circ k) (hw : ws.length = k) :
    Mat K (qs N) (qs N) :=
  fun y x =>
    if ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x then
      (Circ.toCircuit cir).denote (hw ▸ gatherWires ws y) (hw ▸ gatherWires ws x)
    else 0

/-- Wire-list permutation action on `Basis (qs N)` sending `ws₁` values into `ws₀`. -/
def permWires {N : Nat} (ws₀ ws₁ : List (Fin N)) (hlen : ws₁.length = ws₀.length)
    (x : Basis (qs N)) : Basis (qs N) :=
  scatterWires ws₀ (hlen ▸ gatherWires ws₁ x) x

/-- Permutation matrix `⌈σ⌉` on `Basis (qs N)` sending `ws₁` into `ws₀`. -/
def permWiresMat {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    (ws₀ ws₁ : List (Fin N)) (hlen : ws₁.length = ws₀.length) : Mat K (qs N) (qs N) :=
  Mat.ofFun (permWires ws₀ ws₁ hlen)

theorem Basis.flat_cast_qs {m₁ m₂ : Nat} (h : m₁ = m₂) (v : Basis (qs m₁)) :
    Basis.flat (h ▸ v) = Basis.flat v := by
  subst h; rfl

theorem Basis.flat_cast_ports {p₁ p₂ : Ports} (h : p₁ = p₂) (v : Basis p₁) :
    Basis.flat (h ▸ v) = Basis.flat v := by
  subst h; rfl

theorem cast_eq_symm {p₁ p₂ : Ports} (h : p₁ = p₂) {a : Basis p₁} {b : Basis p₂} :
    h ▸ a = b ↔ a = h.symm ▸ b := by
  subst h; rfl

theorem permFlat_flat {N : Nat} (ws₀ ws₁ : List (Fin N)) (hlen : ws₁.length = ws₀.length)
    (x : Basis (qs N)) :
    permFlat N ws₀ ws₁ (Basis.flat x) = Basis.flat (permWires ws₀ ws₁ hlen x) := by
  unfold permFlat permWires
  rw [gatherFlat_flat, ← Basis.flat_cast_qs hlen, scatterFlat_flat]

theorem circGateMat_locality {K : Type} [Scalar K] [GateInterp K] {N : Nat}
    {ws : List (Fin N)} {k : Nat} (cir : Circ k) (hw : ws.length = k) {y x : Basis (qs N)}
    (hne : (circGateMat (K := K) ws cir hw y x) ≠ 0) :
    ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x := by
  unfold circGateMat at hne
  by_cases h : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x
  · exact h
  · simp [h] at hne

theorem permWiresMat_locality {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    {ws₀ ws₁ : List (Fin N)} (hlen : ws₁.length = ws₀.length) {y x : Basis (qs N)}
    (hne : (permWiresMat (K := K) ws₀ ws₁ hlen y x) ≠ 0) :
    ∀ r : Fin N, r ∉ ws₀ → qRead r.val y = qRead r.val x := by
  unfold permWiresMat Mat.ofFun Mat.monomial at hne
  split at hne
  · rename_i heq
    subst heq
    intro r hr
    exact qRead_scatterWires_not_mem ws₀ _ x hr
  · exact absurd rfl hne

theorem ctrlMat_locality {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    {c : List (Fin N × Bool)} {U : Mat K (qs N) (qs N)} {ws : List (Fin N)}
    (hU : ∀ y x, U y x ≠ 0 → ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x)
    {y x : Basis (qs N)} (hne : ctrlMat c U y x ≠ 0) :
    ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x := by
  unfold ctrlMat at hne
  by_cases hc : ctrlSatisfied N c x = true
  · simp only [hc, ite_true] at hne
    exact hU y x hne
  · simp only [hc, Bool.false_eq_true, ite_false] at hne
    split at hne
    · subst ‹y = x›; intro _ _; rfl
    · exact absurd rfl hne

theorem ctrlMat_eq_id_of_false {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    {c : List (Fin N × Bool)} {U : Mat K (qs N) (qs N)} {y x : Basis (qs N)}
    (hf : ctrlSatisfied N c x = false) :
    ctrlMat c U y x = if y = x then 1 else 0 := by
  simp [ctrlMat, hf]

end CtrlOperators

/-! ## Controlled small-step relation `CtrlStep` -/

section CtrlStepDef

/-- Pure coherent configuration `⟨M, |ψ⟩⟩` over `N` qubits and `S` sinks. -/
structure CtrlConfig (K : Type) (N S : Nat) where
  term : CTerm N S
  state : Vec K (qs N)

/-- Redex-level small-step transitions under active branch control list `c`. -/
inductive LocalCtrlStep (K : Type) [Scalar K] [GateInterp K] (N S : Nat) :
    List (Fin N × Bool) → CtrlConfig K N S → CtrlConfig K N S → Prop where
  | beta {c ψ A A' body V} :
      IsCVal V →
      LocalCtrlStep K N S c ⟨.app A (.lam A' body) V, ψ⟩ ⟨body.subst0 V, ψ⟩
  | letUnit {c ψ M₂} :
      LocalCtrlStep K N S c ⟨.letUnit .unit M₂, ψ⟩ ⟨M₂, ψ⟩
  | letPair {c ψ A B V₁ V₂ M₂} :
      IsCVal V₁ → IsCVal V₂ →
      LocalCtrlStep K N S c ⟨.letPair A B (.pair V₁ V₂) M₂, ψ⟩ ⟨M₂.substPair V₁ V₂, ψ⟩
  | letSeq {c ψ A B C₁ V₁ V₂ K₁ K₂} :
      IsCVal V₁ → IsCVal V₂ →
      LocalCtrlStep K N S c ⟨.letSeq A B C₁ (.seq V₁ V₂) K₁ K₂, ψ⟩
        ⟨.seq (K₁.subst0 V₁) (K₂.subst0 V₂), ψ⟩
  | awaitSeq {c ψ V₁ V₂} :
      IsCVal V₁ → IsCVal V₂ →
      LocalCtrlStep K N S c ⟨.await (.seq V₁ V₂), ψ⟩ ⟨.pair V₁ V₂, ψ⟩
  | assocL {c ψ V₁ V₂ V₃} :
      IsCVal V₁ → IsCVal V₂ → IsCVal V₃ →
      LocalCtrlStep K N S c ⟨.assocL (.seq (.seq V₁ V₂) V₃), ψ⟩ ⟨.seq V₁ (.seq V₂ V₃), ψ⟩
  | assocR {c ψ V₁ V₂ V₃} :
      IsCVal V₁ → IsCVal V₂ → IsCVal V₃ →
      LocalCtrlStep K N S c ⟨.assocR (.seq V₁ (.seq V₂ V₃)), ψ⟩ ⟨.seq (.seq V₁ V₂) V₃, ψ⟩
  | interch {c ψ V₁ V₂ V₃ V₄} :
      IsCVal V₁ → IsCVal V₂ → IsCVal V₃ → IsCVal V₄ →
      LocalCtrlStep K N S c ⟨.interch (.pair (.seq V₁ V₂) (.seq V₃ V₄)), ψ⟩
        ⟨.seq (.pair V₁ V₃) (.pair V₂ V₄), ψ⟩
  | letSeqQif {c ψ A B C₁ q M₁ M₀ K₁ K₂} :
      K₁ ≠ .var 0 →
      LocalCtrlStep K N S c
        ⟨.letSeq A B C₁ (.qif (.wire q) M₁ M₀) K₁ K₂, ψ⟩
        ⟨.letSeq C₁ Q C₁ (.qif (.wire q) (K₁.subst0 M₁) (K₁.subst0 M₀)) (.var 0) K₂, ψ⟩
  | sinkPairL {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.pair (.sink ζ (.wire q) M₁) M₂, ψ⟩
        ⟨.sink ζ (.wire q) (.pair M₁ M₂), ψ⟩
  | sinkPairR {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.pair M₁ (.sink ζ (.wire q) M₂), ψ⟩
        ⟨.sink ζ (.wire q) (.pair M₁ M₂), ψ⟩
  | sinkSeqL {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.seq (.sink ζ (.wire q) M₁) M₂, ψ⟩
        ⟨.sink ζ (.wire q) (.seq M₁ M₂), ψ⟩
  | sinkSeqR {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.seq M₁ (.sink ζ (.wire q) M₂), ψ⟩
        ⟨.sink ζ (.wire q) (.seq M₁ M₂), ψ⟩
  | sinkAppL {c ψ A ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.app A (.sink ζ (.wire q) M₁) M₂, ψ⟩
        ⟨.sink ζ (.wire q) (.app A M₁ M₂), ψ⟩
  | sinkAppR {c ψ A ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.app A M₁ (.sink ζ (.wire q) M₂), ψ⟩
        ⟨.sink ζ (.wire q) (.app A M₁ M₂), ψ⟩
  | sinkLetUnitL {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.letUnit (.sink ζ (.wire q) M₁) M₂, ψ⟩
        ⟨.sink ζ (.wire q) (.letUnit M₁ M₂), ψ⟩
  | sinkLetUnitR {c ψ ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.letUnit M₁ (.sink ζ (.wire q) M₂), ψ⟩
        ⟨.sink ζ (.wire q) (.letUnit M₁ M₂), ψ⟩
  | sinkLetPair {c ψ A B ζ q M₁ M₂} :
      LocalCtrlStep K N S c ⟨.letPair A B (.sink ζ (.wire q) M₁) M₂, ψ⟩
        ⟨.sink ζ (.wire q) (.letPair A B M₁ M₂), ψ⟩
  | sinkLetSeq {c ψ A B C₁ ζ q M K₁ K₂} :
      LocalCtrlStep K N S c ⟨.letSeq A B C₁ (.sink ζ (.wire q) M) K₁ K₂, ψ⟩
        ⟨.sink ζ (.wire q) (.letSeq A B C₁ M K₁ K₂), ψ⟩
  | sinkAwait {c ψ ζ q M} :
      LocalCtrlStep K N S c ⟨.await (.sink ζ (.wire q) M), ψ⟩
        ⟨.sink ζ (.wire q) (.await M), ψ⟩
  | sinkAssocL {c ψ ζ q M} :
      LocalCtrlStep K N S c ⟨.assocL (.sink ζ (.wire q) M), ψ⟩
        ⟨.sink ζ (.wire q) (.assocL M), ψ⟩
  | sinkAssocR {c ψ ζ q M} :
      LocalCtrlStep K N S c ⟨.assocR (.sink ζ (.wire q) M), ψ⟩
        ⟨.sink ζ (.wire q) (.assocR M), ψ⟩
  | sinkInterch {c ψ ζ q M} :
      LocalCtrlStep K N S c ⟨.interch (.sink ζ (.wire q) M), ψ⟩
        ⟨.sink ζ (.wire q) (.interch M), ψ⟩
  | sinkQifCond {c ψ ζ q C M₁ M₀} :
      LocalCtrlStep K N S c ⟨.qif (.sink ζ (.wire q) C) M₁ M₀, ψ⟩
        ⟨.sink ζ (.wire q) (.qif C M₁ M₀), ψ⟩
  | sinkSink {c ψ ζ₁ ζ₂ q₂ M₁ M₂} :
      LocalCtrlStep K N S c ⟨.sink ζ₁ (.sink ζ₂ (.wire q₂) M₁) M₂, ψ⟩
        ⟨.sink ζ₂ (.wire q₂) (.sink ζ₁ M₁ M₂), ψ⟩
  | sinkSwap {c ψ ζ₁ ζ₂ q₁ q₂ M} :
      ζ₂.val < ζ₁.val →
      LocalCtrlStep K N S c ⟨.sink ζ₁ (.wire q₁) (.sink ζ₂ (.wire q₂) M), ψ⟩
        ⟨.sink ζ₂ (.wire q₂) (.sink ζ₁ (.wire q₁) M), ψ⟩
  | ctrlGate {c ψ A k cir V ws} (hwire : cWireTuple? V = some ws) (hw : ws.length = k)
      (hnd : ws.Nodup) (hdisj : ∀ qb ∈ c, qb.1 ∉ ws) :
      LocalCtrlStep K N S c
        ⟨.app A (.gate k cir) V, ψ⟩
        ⟨V, ctrlMat c (circGateMat ws cir hw) ⬝ ψ⟩
  | ctrlPermMerge {c ψ q M₁ M₀ s₀ ws₀ ws₁ V₀}
      (hready : readyQifMerge? q M₁ M₀ = some (s₀, ws₀, ws₁, V₀))
      (hlen : ws₁.length = ws₀.length) (hnd : ws₀.Nodup) (hperm : List.Perm ws₀ ws₁)
      (hdisj : ∀ qb ∈ c, qb.1 ∉ ws₀) :
      LocalCtrlStep K N S c
        ⟨.qif (.wire q) M₁ M₀, ψ⟩
        ⟨wrapSinks s₀ (.seq V₀ (.wire q)),
          ctrlMat ((q, true) :: c) (permWiresMat ws₀ ws₁ hlen) ⬝ ψ⟩

/-- Controlled small-step reduction `⟨|ψ⟩, E_c[R]⟩ ⟶ ⟨|ψ'⟩, E_c[R']⟩`. -/
inductive CtrlStep (K : Type) [Scalar K] [GateInterp K] (N S : Nat) :
    CtrlConfig K N S → CtrlConfig K N S → Prop where
  | ctxStep {c : List (Fin N × Bool)} (E : CtrlCtx N S c) {st st' : CtrlConfig K N S} :
      LocalCtrlStep K N S c st st' →
      CtrlStep K N S ⟨E.plug st.term, st.state⟩ ⟨E.plug st'.term, st'.state⟩

/-- Reflexive-transitive closure of `CtrlStep`. -/
inductive CtrlStar (K : Type) [Scalar K] [GateInterp K] (N S : Nat) :
    CtrlConfig K N S → CtrlConfig K N S → Prop where
  | refl (st : CtrlConfig K N S) : CtrlStar K N S st st
  | step {st₁ st₂ st₃ : CtrlConfig K N S} :
      CtrlStep K N S st₁ st₂ → CtrlStar K N S st₂ st₃ → CtrlStar K N S st₁ st₃

theorem CtrlStar.trans {K : Type} [Scalar K] [GateInterp K] {N S : Nat}
    {st₁ st₂ st₃ : CtrlConfig K N S} :
    CtrlStar K N S st₁ st₂ → CtrlStar K N S st₂ st₃ → CtrlStar K N S st₁ st₃
  | .refl _, h => h
  | .step s h₁, h₂ => .step s (h₁.trans h₂)

end CtrlStepDef

/-! ## Ideal term & configuration tensor semantics -/

section CtrlSemantics

/-- Bound environment entry `(T, α : Asn T)`. -/
abbrev EnvEntry := Σ T : Ty, Asn T

/-- Drop element at index `k` from a heterogeneous list. -/
def dropAt : Nat → List EnvEntry → List EnvEntry
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: dropAt k xs

/-- Insert element `e` at index `k` of a heterogeneous list. -/
def insertAt : Nat → EnvEntry → List EnvEntry → List EnvEntry
  | 0, e, xs => e :: xs
  | _ + 1, e, [] => [e]
  | k + 1, e, x :: xs => x :: insertAt k e xs

theorem getElem?_dropAt_lt : ∀ {k idx : Nat} {env : List EnvEntry},
    k < idx → (dropAt idx env)[k]? = env[k]?
  | _, _ + 1, [], _ => rfl
  | 0, _ + 1, _ :: _, _ => rfl
  | k + 1, idx + 1, _ :: xs, hlt => by
    simp only [dropAt, List.getElem?_cons_succ]
    exact getElem?_dropAt_lt (Nat.lt_of_succ_lt_succ hlt)

theorem getElem?_dropAt_ge : ∀ {k idx : Nat} {env : List EnvEntry},
    idx ≤ k → (dropAt idx env)[k]? = env[k + 1]?
  | k, 0, [], _ => rfl
  | k, 0, _ :: _, _ => rfl
  | k, idx + 1, [], _ => by cases k <;> rfl
  | 0, idx + 1, _ :: _, hle => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | k + 1, idx + 1, _ :: xs, hle => by
    simp only [dropAt, List.getElem?_cons_succ]
    exact getElem?_dropAt_ge (Nat.le_of_succ_le_succ hle)

theorem getElem?_insertAt_lt : ∀ {k idx : Nat} {e : EnvEntry} {env : List EnvEntry},
    k < idx → idx ≤ env.length → (insertAt idx e env)[k]? = env[k]?
  | _, _ + 1, _, [], _, hle => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | 0, _ + 1, _, _ :: _, _, _ => rfl
  | k + 1, idx + 1, e, _ :: xs, hlt, hle => by
    simp only [insertAt, List.getElem?_cons_succ]
    exact getElem?_insertAt_lt (Nat.lt_of_succ_lt_succ hlt) (Nat.le_of_succ_le_succ hle)

theorem getElem?_insertAt_eq : ∀ {idx : Nat} {e : EnvEntry} {env : List EnvEntry},
    idx ≤ env.length → (insertAt idx e env)[idx]? = some e
  | 0, _, _, _ => rfl
  | idx + 1, _, [], hle => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | idx + 1, e, _ :: xs, hle => by
    simp only [insertAt, List.getElem?_cons_succ]
    exact getElem?_insertAt_eq (Nat.le_of_succ_le_succ hle)

theorem getElem?_insertAt_gt : ∀ {k idx : Nat} {e : EnvEntry} {env : List EnvEntry},
    idx < k → idx ≤ env.length → (insertAt idx e env)[k]? = env[k - 1]?
  | 0, _, _, _, hlt, _ => absurd hlt (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _ => rfl
  | k + 1, idx + 1, _, [], _, hle => absurd hle (Nat.not_le_of_gt (Nat.succ_pos _))
  | k + 1, idx + 1, e, _ :: xs, hlt, hle => by
    simp only [insertAt, List.getElem?_cons_succ]
    have h := getElem?_insertAt_gt (k := k) (idx := idx) (e := e) (env := xs)
      (Nat.lt_of_succ_lt_succ hlt) (Nat.le_of_succ_le_succ hle)
    cases k with
    | zero => omega
    | succ k' => exact h

section SemDef
variable {K : Type} [Scalar K] [GateInterp K]

/-- Ideal amplitude tensor of a `CTerm N S` relative to register basis `x`, sink basis `s`,
bound variable assignment list `env`, type `A`, and port assignment `β : Asn A`. -/
def semTerm {N S : Nat} : (M : CTerm N S) → (A : Ty) →
    List EnvEntry → Basis (qs N) → Basis (qs S) → Asn A → K
  | .var k, A, env, _, _, β =>
    match env[k]? with
    | some ⟨T, α⟩ => if h : T = A then if β = (h ▸ α) then 1 else 0 else 0
    | none => 0
  | .wire q, .qreg 1, _, x, _, β =>
    if β.1.1 = qRead q.val x then 1 else 0
  | .wire _, _, _, _, _, _ => 0
  | .unit, .one, _, _, _, _ => 1
  | .unit, _, _, _, _, _ => 0
  | .pair M₁ M₂, .tensor A₁ A₂, env, x, s, β =>
    semTerm M₁ A₁ env x s ((split β.1).1, (split β.2).1) *
    semTerm M₂ A₂ env x s ((split β.1).2, (split β.2).2)
  | .pair .., _, _, _, _, _ => 0
  | .seq M₁ M₂, .seq A₁ A₂, env, x, s, β =>
    semTerm M₁ A₁ env x s ((split β.1).1, (split β.2).1) *
    semTerm M₂ A₂ env x s ((split β.1).2, (split β.2).2)
  | .seq .., _, _, _, _, _ => 0
  | .lam A₀ body, .arr A₁ B, env, x, s, β =>
    if h : A₁ = A₀ then
      let α : Asn A₀ := h ▸ ((split β.2).1, (split β.1).1)
      semTerm body B (⟨A₀, α⟩ :: env) x s ((split β.1).2, (split β.2).2)
    else 0
  | .lam .., _, _, _, _, _ => 0
  | .app A₀ M₁ M₂, A, env, x, s, β =>
    asum A₀ fun α =>
      semTerm M₁ (.arr A₀ A) env x s (append α.2 β.1, append α.1 β.2) *
      semTerm M₂ A₀ env x s α
  | .letUnit M₁ M₂, A, env, x, s, β =>
    semTerm M₁ .one env x s ((), ()) * semTerm M₂ A env x s β
  | .letPair A₁ A₂ M₁ M₂, A, env, x, s, β =>
    asum (.tensor A₁ A₂) fun α =>
      semTerm M₁ (.tensor A₁ A₂) env x s α *
      semTerm M₂ A
        (⟨A₁, ((split α.1).1, (split α.2).1)⟩ ::
          ⟨A₂, ((split α.1).2, (split α.2).2)⟩ :: env) x s β
  | .letSeq A₁ A₂ _ M K₁ K₂, .seq D₁ D₂, env, x, s, β =>
    asum (.seq A₁ A₂) fun α =>
      semTerm M (.seq A₁ A₂) env x s α *
      (semTerm K₁ D₁ (⟨A₁, ((split α.1).1, (split α.2).1)⟩ :: env) x s
        ((split β.1).1, (split β.2).1) *
       semTerm K₂ D₂ (⟨A₂, ((split α.1).2, (split α.2).2)⟩ :: env) x s
        ((split β.1).2, (split β.2).2))
  | .letSeq .., _, _, _, _, _ => 0
  | .await M, .tensor A₁ A₂, env, x, s, β =>
    semTerm M (.seq A₁ A₂) env x s β
  | .await _, _, _, _, _, _ => 0
  | .assocL M, .seq A₁ (.seq A₂ A₃), env, x, s, β =>
    semTerm M (.seq (.seq A₁ A₂) A₃) env x s (Basis.unassoc β.1, Basis.unassoc β.2)
  | .assocL _, _, _, _, _, _ => 0
  | .assocR M, .seq (.seq A₁ A₂) A₃, env, x, s, β =>
    semTerm M (.seq A₁ (.seq A₂ A₃)) env x s (Basis.assoc β.1, Basis.assoc β.2)
  | .assocR _, _, _, _, _, _ => 0
  | .interch M, .seq (.tensor A₁ A₂) (.tensor B₁ B₂), env, x, s, β =>
    semTerm M (.tensor (.seq A₁ B₁) (.seq A₂ B₂)) env x s (Basis.mid β.1, Basis.mid β.2)
  | .interch _, _, _, _, _, _ => 0
  | .qif C M₁ M₀, .seq A (.qreg 1), env, x, s, β =>
    semTerm C Q env x s ((split β.1).2, ()) *
      (if (split β.1).2.1 = 0
       then semTerm M₀ A env x s ((split β.1).1, (split β.2).1)
       else semTerm M₁ A env x s ((split β.1).1, (split β.2).1))
  | .qif .., _, _, _, _, _ => 0
  | .sink ζ M₁ M₂, A, env, x, s, β =>
    semTerm M₁ Q env x s ((qRead ζ.val s, ()), ()) * semTerm M₂ A env x s β
  | .gate k cir, .arr A₁ A₂, _, _, _, β =>
    if h : A₁ = qTupleTy k ∧ A₂ = qTupleTy k then
      (Circ.toCircuit cir).denote
        (qTupleTy_ports_true k ▸ h.2 ▸ (split β.1).2)
        (qTupleTy_ports_true k ▸ h.1 ▸ (split β.2).1)
    else 0
  | .gate .., _, _, _, _, _ => 0

/-- Ideal denotation `⟦M⟧(|ψ⟩)` of a closed configuration `⟨M, |ψ⟩⟩`. -/
def semConfig {N S : Nat} (M : CTerm N S) (A : Ty) (ψ : Vec K (qs N))
    (s : Basis (qs S)) (β : Asn A) : K :=
  bsum (qs N) fun x => semTerm M A [] x s β * ψ x ()

end SemDef

/-! ## Linear splitting, `HasCType` inversion, weakening, and substitution -/

section TypingHelpers

theorem linSplit_append {α : Type} : (l₁ l₂ : List α) → LinSplit (l₁ ++ l₂) l₁ l₂
  | [], _ => by
    induction ‹List α› with
    | nil => exact .nil
    | cons x l ih => exact .right ih
  | _ :: l₁, l₂ => .left (linSplit_append l₁ l₂)

theorem linSplit_perm_append {α : Type} : ∀ {l l₁ l₂ : List α},
    LinSplit l l₁ l₂ → List.Perm (l₁ ++ l₂) l
  | _, _, _, .nil => .refl _
  | _, _, _, .left h => .cons _ (linSplit_perm_append h)
  | _, _, _, .right h => (List.perm_middle).trans (.cons _ (linSplit_perm_append h))

theorem linSplit_mem_left {α : Type} : ∀ {l l₁ l₂ : List α},
    LinSplit l l₁ l₂ → ∀ {x}, x ∈ l₁ → x ∈ l
  | _, _, _, .left h, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (linSplit_mem_left h hm')
  | _, _, _, .right h, _, hm => List.mem_cons_of_mem _ (linSplit_mem_left h hm)

theorem linSplit_mem_right {α : Type} : ∀ {l l₁ l₂ : List α},
    LinSplit l l₁ l₂ → ∀ {x}, x ∈ l₂ → x ∈ l
  | _, _, _, .left h, _, hm => List.mem_cons_of_mem _ (linSplit_mem_right h hm)
  | _, _, _, .right h, _, hm => by
    rcases List.mem_cons.mp hm with rfl | hm'
    · exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (linSplit_mem_right h hm')

theorem linSplit_nodup {α : Type} : ∀ {l l₁ l₂ : List α},
    LinSplit l l₁ l₂ → l.Nodup → l₁.Nodup ∧ l₂.Nodup ∧ (∀ x ∈ l₁, x ∉ l₂)
  | _, _, _, .nil, _ => ⟨List.nodup_nil, List.nodup_nil, fun _ h => nomatch h⟩
  | x :: l, _ :: l₁, l₂, .left hs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨h1, h2, hd⟩ := linSplit_nodup hs hnd'
    refine ⟨List.nodup_cons.mpr ⟨fun hm => hx (linSplit_mem_left hs hm), h1⟩, h2, fun z hz hzm => ?_⟩
    rcases List.mem_cons.mp hz with rfl | hz'
    · exact hx (linSplit_mem_right hs hzm)
    · exact hd z hz' hzm
  | x :: l, l₁, _ :: l₂, .right hs, hnd => by
    obtain ⟨hx, hnd'⟩ := List.nodup_cons.mp hnd
    obtain ⟨h1, h2, hd⟩ := linSplit_nodup hs hnd'
    refine ⟨h1, List.nodup_cons.mpr ⟨fun hm => hx (linSplit_mem_right hs hm), h2⟩, fun z hz hzm => ?_⟩
    rcases List.mem_cons.mp hzm with rfl | hzm'
    · exact hx (linSplit_mem_left hs hz)
    · exact hd z hz hzm'

theorem linSplit_perm_left_disjoint {α : Type} {l l₁ l₂ l₁' : List α}
    (hs : LinSplit l l₁ l₂) (hnd : l.Nodup) (hp : List.Perm l₁' l₁) :
    ∀ x ∈ l₁', x ∉ l₂ := by
  have hd := (linSplit_nodup hs hnd).2.2
  intro x hx
  exact hd x (hp.mem_iff.mp hx)

theorem linSplit_append_left {α : Type} : ∀ {l l₁ l₂ : List α} (l₃ : List α),
    LinSplit l l₁ l₂ → LinSplit (l ++ l₃) (l₁ ++ l₃) l₂
  | _, _, _, l₃, .nil => by simpa using linSplit_append l₃ []
  | _, _, _, l₃, .left h => .left (linSplit_append_left l₃ h)
  | _, _, _, l₃, .right h => .right (linSplit_append_left l₃ h)

theorem linSplit_append_right {α : Type} : ∀ {l l₁ l₂ : List α} (l₃ : List α),
    LinSplit l l₁ l₂ → LinSplit (l ++ l₃) l₁ (l₂ ++ l₃)
  | _, _, _, l₃, .nil => by simpa using linSplit_append [] l₃
  | _, _, _, l₃, .left h => .left (linSplit_append_right l₃ h)
  | _, _, _, l₃, .right h => .right (linSplit_append_right l₃ h)

theorem HasCType_shift_eq_self {N S : Nat} : ∀ {Γ Δ Ω M A},
    HasCType N S Γ Δ Ω M A → ∀ c, Γ.length ≤ c → M.shift c = M := by
  intro Γ Δ Ω M A ht
  induction ht with
  | var hs =>
    intro c hle
    have hlt := Nat.lt_of_lt_of_le (singleVarCtx_lt hs) hle
    simp [CTerm.shift, hlt]
  | wire | unit | gate => intro c _; rfl
  | pair hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | seq hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | lam _ ih =>
    intro c hle
    simp [CTerm.shift, ih (c + 1) (Nat.succ_le_succ hle)]
  | app hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | letUnit hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | letPair hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    have h1 := ih₁ c (hl₁ ▸ hle)
    have h2 := ih₂ (c + 2) (by simp only [List.length_cons] at *; omega)
    simp only [CTerm.shift, h1, h2]
  | letSeq hs _ _ hs₂ _ _ _ _ _ ihM ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    obtain ⟨hl₂₁, hl₂₂⟩ := splitOpt_length hs₂
    have hM := ihM c (hl₁ ▸ hle)
    have h1 := ih₁ (c + 1) (by simp only [List.length_cons] at *; omega)
    have h2 := ih₂ (c + 1) (by simp only [List.length_cons] at *; omega)
    simp only [CTerm.shift, hM, h1, h2]
  | await _ ih => intro c hle; simp [CTerm.shift, ih c hle]
  | assocL _ ih => intro c hle; simp [CTerm.shift, ih c hle]
  | assocR _ ih => intro c hle; simp [CTerm.shift, ih c hle]
  | interch _ ih => intro c hle; simp [CTerm.shift, ih c hle]
  | qif hs _ _ _ _ _ ihc ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ihc c (hl₁ ▸ hle), ih₁ c (hl₂ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | sink hs _ _ _ _ ih₁ ih₂ =>
    intro c hle
    obtain ⟨hl₁, hl₂⟩ := splitOpt_length hs
    simp [CTerm.shift, ih₁ c (hl₁ ▸ hle), ih₂ c (hl₂ ▸ hle)]
  | perm _ _ _ ih => intro c hle; exact ih c hle

theorem splitOpt_allNone_iff {Γ Γ₁ Γ₂ : List (Option Ty)}
    (hs : SplitOpt Γ Γ₁ Γ₂) (hΓ : AllNone Γ) : AllNone Γ₁ ∧ AllNone Γ₂ := by
  induction hs with
  | nil => exact ⟨trivial, trivial⟩
  | none _ ih => exact ih hΓ
  | left _ _ => exact False.elim hΓ
  | right _ _ => exact False.elim hΓ

theorem splitOpt_append_allNone : ∀ {P Γ Γ₁ Γ₂ : List (Option Ty)},
    SplitOpt (P ++ Γ) Γ₁ Γ₂ → AllNone Γ →
    ∃ P₁ P₂ Γ₁' Γ₂', Γ₁ = P₁ ++ Γ₁' ∧ Γ₂ = P₂ ++ Γ₂' ∧
      SplitOpt P P₁ P₂ ∧ SplitOpt Γ Γ₁' Γ₂' ∧ AllNone Γ₁' ∧ AllNone Γ₂'
  | [], _, _, _, hs, hΓ =>
    have ⟨h₁, h₂⟩ := splitOpt_allNone_iff hs hΓ
    ⟨[], [], _, _, rfl, rfl, .nil, hs, h₁, h₂⟩
  | _ :: P, Γ, _, _, hs, hΓ => by
    cases hs with
    | none h =>
      obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, hG, h1, h2⟩ := splitOpt_append_allNone h hΓ
      exact ⟨none :: P₁, none :: P₂, Γ₁', Γ₂', rfl, rfl, .none hP, hG, h1, h2⟩
    | left h =>
      obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, hG, h1, h2⟩ := splitOpt_append_allNone h hΓ
      exact ⟨some _ :: P₁, none :: P₂, Γ₁', Γ₂', rfl, rfl, .left hP, hG, h1, h2⟩
    | right h =>
      obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, hG, h1, h2⟩ := splitOpt_append_allNone h hΓ
      exact ⟨none :: P₁, some _ :: P₂, Γ₁', Γ₂', rfl, rfl, .right hP, hG, h1, h2⟩

theorem allNone_not_singleVarCtx {A : Ty} : ∀ {Γ : List (Option Ty)} {k : Nat},
    AllNone Γ → singleVarCtx A Γ k → False
  | [], _, _, hs => nomatch hs
  | none :: _, 0, _, hs => nomatch hs
  | none :: Γ', k' + 1, hΓ, hs => allNone_not_singleVarCtx (Γ := Γ') (k := k') hΓ hs
  | some _ :: _, _, hΓ, _ => False.elim hΓ

theorem singleVarCtx_lt_of_allNone {A : Ty} : ∀ {P Γ : List (Option Ty)} {k : Nat},
    singleVarCtx A (P ++ Γ) k → AllNone Γ → k < P.length
  | [], _, _, hs, hΓ => False.elim (allNone_not_singleVarCtx hΓ hs)
  | x :: P, Γ, k, hs, hΓ => by
    cases x with
    | none =>
      cases k with
      | zero => exact False.elim hs
      | succ k => exact Nat.succ_lt_succ (singleVarCtx_lt_of_allNone hs hΓ)
    | some _ =>
      cases k with
      | zero => exact Nat.zero_lt_succ _
      | succ _ => exact False.elim hs

theorem hasCType_weaken_allNone {N S : Nat} {P : List (Option Ty)} (hP : AllNone P) :
    ∀ {Γ Δ Ω M A}, HasCType N S Γ Δ Ω M A → HasCType N S (Γ ++ P) Δ Ω M A := by
  intro Γ Δ Ω M A ht
  induction ht with
  | var hs => exact .var (singleVarCtx_weaken_right hP _ _ hs)
  | wire hΓ => exact .wire (allNone_append.mpr ⟨hΓ, hP⟩)
  | unit hΓ => exact .unit (allNone_append.mpr ⟨hΓ, hP⟩)
  | pair hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .pair (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | seq hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .seq (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | lam _ ih => exact .lam ih
  | app hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .app (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | letUnit hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .letUnit (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | letPair hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .letPair (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | letSeq hs hΔ hΩ hs₂ hΔ₂ hΩ₂ _ _ _ ihM ih₁ ih₂ =>
    exact .letSeq (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ
      (splitOpt_append_mk hs₂ (splitOpt_allNone hP)) hΔ₂ hΩ₂ ihM ih₁ ih₂
  | await _ ih => exact .await ih
  | assocL _ ih => exact .assocL ih
  | assocR _ ih => exact .assocR ih
  | interch _ ih => exact .interch ih
  | qif hs hΔ hΩ _ _ _ ihc ih₁ ih₂ =>
    exact .qif (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ihc ih₁ ih₂
  | sink hs hΔ hΩ _ _ ih₁ ih₂ =>
    exact .sink (splitOpt_append_mk hs (splitOpt_allNone hP)) hΔ hΩ ih₁ ih₂
  | gate c hΓ => exact .gate c (allNone_append.mpr ⟨hΓ, hP⟩)
  | perm hpΔ hpΩ _ ih => exact .perm hpΔ hpΩ ih

theorem hasCType_of_nil {N S : Nat} {Δ : List (Fin N)} {Ω : List (Fin S)} {M : CTerm N S} {A : Ty}
    (ht : HasCType N S [] Δ Ω M A) {Γ : List (Option Ty)} (hΓ : AllNone Γ) :
    HasCType N S Γ Δ Ω M A := by
  simpa using hasCType_weaken_allNone hΓ ht

theorem hasCType_subst_none {N S : Nat} (V : CTerm N S) :
    ∀ {Γ Δ Ω M A}, HasCType N S Γ Δ Ω M A →
      ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ none :: Γ₀ →
        HasCType N S (P ++ Γ₀) Δ Ω (M.subst P.length V) A := by
  intro Γ Δ Ω M A ht
  induction ht generalizing V with
  | var hs =>
    intro P Γ₀ e; subst e
    obtain ⟨hne, hs'⟩ := singleVarCtx_drop_none hs
    simp only [CTerm.subst, hne, ite_false]
    split <;> exact .var (by simpa [*] using hs')
  | wire hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .wire (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | unit hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .unit (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | pair hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .pair (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | seq hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .seq (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | lam _ ih =>
    intro P Γ₀ e; subst e
    exact .lam (ih (V.shift 0) (P := _ :: P) rfl)
  | app hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .app (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | letUnit hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .letUnit (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | letPair hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .letPair (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁)
      (by simpa [hlen₂] using ih₂ ((V.shift 0).shift 0) (P := _ :: _ :: P₂) (by simp [e₂]))
  | letSeq hs hΔ hΩ hs₂ hΔ₂ hΩ₂ _ _ _ ihM ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    subst e₂
    obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, e₂₁, e₂₂, hP₂, hΓ₂⟩ := splitOpt_append_none hs₂
    have hlen₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
    have hlen₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
    exact .letSeq (splitOpt_append_mk hP hΓ) hΔ hΩ (splitOpt_append_mk hP₂ hΓ₂) hΔ₂ hΩ₂
      (hlen₁ ▸ ihM V e₁)
      (by simpa [hlen₂, hlen₂₁] using ih₁ (V.shift 0) (P := _ :: P₂₁) (by simp [e₂₁]))
      (by simpa [hlen₂, hlen₂₂] using ih₂ (V.shift 0) (P := _ :: P₂₂) (by simp [e₂₂]))
  | await _ ih => intro P Γ₀ e; exact .await (ih V e)
  | assocL _ ih => intro P Γ₀ e; exact .assocL (ih V e)
  | assocR _ ih => intro P Γ₀ e; exact .assocR (ih V e)
  | interch _ ih => intro P Γ₀ e; exact .interch (ih V e)
  | qif hs hΔ hΩ _ _ _ ihc ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .qif (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ihc V e₁)
      (hlen₂ ▸ ih₁ V e₂) (hlen₂ ▸ ih₂ V e₂)
  | sink hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, hΓ⟩ := splitOpt_append_none hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    exact .sink (splitOpt_append_mk hP hΓ) hΔ hΩ (hlen₁ ▸ ih₁ V e₁) (hlen₂ ▸ ih₂ V e₂)
  | gate c hΓ =>
    intro P Γ₀ e; subst e; rw [allNone_append] at hΓ
    exact .gate c (allNone_append.mpr ⟨hΓ.1, hΓ.2⟩)
  | perm hpΔ hpΩ _ ih => intro P Γ₀ e; exact .perm hpΔ hpΩ (ih V e)

theorem hasCType_subst_closed {N S : Nat} {Δ_V : List (Fin N)} {Ω_V : List (Fin S)}
    {V : CTerm N S} {B : Ty} (hV : HasCType N S [] Δ_V Ω_V V B) :
    ∀ {Γ Δ₁ Ω₁ M A}, HasCType N S Γ Δ₁ Ω₁ M A →
      ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ some B :: Γ₀ →
        HasCType N S (P ++ Γ₀) (Δ₁ ++ Δ_V) (Ω₁ ++ Ω_V) (M.subst P.length V) A := by
  have hshift : V.shift 0 = V := HasCType_shift_eq_self hV 0 (Nat.le_refl 0)
  intro Γ Δ₁ Ω₁ M A ht
  induction ht with
  | var hs =>
    intro P Γ₀ e; subst e
    obtain ⟨rfl, hk, hP, hΓ₀⟩ := singleVarCtx_at_some hs
    simp only [CTerm.subst, hk, ite_true, List.nil_append]
    exact hasCType_of_nil hV (allNone_append.mpr ⟨hP, hΓ₀⟩)
  | wire hΓ | unit hΓ | gate _ hΓ =>
    intro P Γ₀ e; subst e
    exfalso; rw [allNone_append] at hΓ; exact hΓ.2
  | pair hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .pair (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .pair (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ ih₂ rfl)
  | seq hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .seq (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .seq (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ ih₂ rfl)
  | lam _ ih =>
    intro P Γ₀ e; subst e
    simpa [CTerm.subst, hshift] using .lam (ih (P := _ :: P) rfl)
  | app hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .app (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .app (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ ih₂ rfl)
  | letUnit hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .letUnit (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .letUnit (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ ih₂ rfl)
  | letPair hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .letPair (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl)
        (by simpa [hlen₂] using hasCType_subst_none ((V.shift 0).shift 0) ‹_› (P := _ :: _ :: P₂) rfl)
    · exact .letPair (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl)
        (by simpa [CTerm.subst, hshift, hlen₂] using ih₂ (P := _ :: _ :: P₂) rfl)
  | letSeq hs hΔ hΩ hs₂ hΔ₂ hΩ₂ hM hK₁ hK₂ ihM ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, e₂₁, e₂₂, hP₂, hΓ₂⟩ := splitOpt_append_none hs₂
      have hlen₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
      have hlen₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
      exact .letSeq (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (splitOpt_append_mk hP₂ hΓ₂) hΔ₂ hΩ₂
        (hlen₁ ▸ ihM rfl)
        (by simpa [hlen₂, hlen₂₁] using hasCType_subst_none (V.shift 0) hK₁ (P := _ :: P₂₁) (by simp [e₂₁]))
        (by simpa [hlen₂, hlen₂₂] using hasCType_subst_none (V.shift 0) hK₂ (P := _ :: P₂₂) (by simp [e₂₂]))
    · obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, hP₂, hΓ₂, hLR₂⟩ := splitOpt_append_some hs₂
      have hlen₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
      have hlen₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
      rcases hLR₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact .letSeq (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
          (linSplit_append_right Ω_V hΩ) (splitOpt_append_mk hP₂ hΓ₂)
          (linSplit_append_left Δ_V hΔ₂) (linSplit_append_left Ω_V hΩ₂)
          (hlen₁ ▸ hasCType_subst_none V hM rfl)
          (by simpa [CTerm.subst, hshift, hlen₂, hlen₂₁] using ih₁ (P := _ :: P₂₁) rfl)
          (by simpa [hlen₂, hlen₂₂] using hasCType_subst_none (V.shift 0) hK₂ (P := _ :: P₂₂) rfl)
      · exact .letSeq (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
          (linSplit_append_right Ω_V hΩ) (splitOpt_append_mk hP₂ hΓ₂)
          (linSplit_append_right Δ_V hΔ₂) (linSplit_append_right Ω_V hΩ₂)
          (hlen₁ ▸ hasCType_subst_none V hM rfl)
          (by simpa [hlen₂, hlen₂₁] using hasCType_subst_none (V.shift 0) hK₁ (P := _ :: P₂₁) rfl)
          (by simpa [CTerm.subst, hshift, hlen₂, hlen₂₂] using ih₂ (P := _ :: P₂₂) rfl)
  | await _ ih => intro P Γ₀ e; exact .await (ih e)
  | assocL _ ih => intro P Γ₀ e; exact .assocL (ih e)
  | assocR _ ih => intro P Γ₀ e; exact .assocR (ih e)
  | interch _ ih => intro P Γ₀ e; exact .interch (ih e)
  | qif hs hΔ hΩ _ _ _ ihc ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .qif (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ihc rfl)
        (hlen₂ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .qif (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl)
        (hlen₂ ▸ ih₁ rfl) (hlen₂ ▸ ih₂ rfl)
  | sink hs hΔ hΩ _ _ ih₁ ih₂ =>
    intro P Γ₀ e; subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, hΓ, hLR⟩ := splitOpt_append_some hs
    have hlen₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hlen₂ : P₂.length = P.length := (splitOpt_length hP).2
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact .sink (splitOpt_append_mk hP hΓ) (linSplit_append_left Δ_V hΔ)
        (linSplit_append_left Ω_V hΩ) (hlen₁ ▸ ih₁ rfl) (hlen₂ ▸ hasCType_subst_none V ‹_› rfl)
    · exact .sink (splitOpt_append_mk hP hΓ) (linSplit_append_right Δ_V hΔ)
        (linSplit_append_right Ω_V hΩ) (hlen₁ ▸ hasCType_subst_none V ‹_› rfl) (hlen₂ ▸ ih₂ rfl)
  | perm hpΔ hpΩ _ ih =>
    intro P Γ₀ e
    exact .perm (hpΔ.append_right Δ_V) (hpΩ.append_right Ω_V) (ih e)

theorem hasCType_subst0 {N S : Nat} {Δ₁ Δ₂ : List (Fin N)} {Ω₁ Ω₂ : List (Fin S)}
    {M V : CTerm N S} {A B : Ty}
    (hM : HasCType N S [some A] Δ₁ Ω₁ M B) (hV : HasCType N S [] Δ₂ Ω₂ V A) :
    HasCType N S [] (Δ₁ ++ Δ₂) (Ω₁ ++ Ω₂) (M.subst0 V) B :=
  hasCType_subst_closed hV hM (P := []) (Γ₀ := []) rfl

theorem hasCType_substPair {N S : Nat} {Δ₁ Δ₂ Δ₃ : List (Fin N)} {Ω₁ Ω₂ Ω₃ : List (Fin S)}
    {K V₁ V₂ : CTerm N S} {A B C : Ty}
    (hK : HasCType N S [some A, some B] Δ₃ Ω₃ K C)
    (hV₁ : HasCType N S [] Δ₁ Ω₁ V₁ A) (hV₂ : HasCType N S [] Δ₂ Ω₂ V₂ B) :
    HasCType N S [] ((Δ₃ ++ Δ₁) ++ Δ₂) ((Ω₃ ++ Ω₁) ++ Ω₂) (K.substPair V₁ V₂) C :=
  hasCType_subst0 (hasCType_subst_closed hV₁ hK (P := []) (Γ₀ := [some B]) rfl) hV₂

/-! ## Structural inversion for `HasCType` (up to `perm`) -/

theorem hasCType_inv_wire {N S : Nat} {Γ Δ Ω q A}
    (ht : HasCType N S Γ Δ Ω (.wire q) A) :
    AllNone Γ ∧ A = Q ∧ List.Perm [q] Δ ∧ Ω = [] := by
  generalize he : CTerm.wire (S := S) q = M at ht
  induction ht with
  | wire hΓ => cases he; exact ⟨hΓ, rfl, .refl _, rfl⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨hΓ, rfl, hΔ, rfl⟩ := ih he
    exact ⟨hΓ, rfl, hΔ.trans hpΔ, List.Perm.eq_nil hpΩ.symm⟩
  | var | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_unit {N S : Nat} {Γ Δ Ω A}
    (ht : HasCType N S Γ Δ Ω .unit A) :
    AllNone Γ ∧ A = .one ∧ Δ = [] ∧ Ω = [] := by
  generalize he : (CTerm.unit : CTerm N S) = M at ht
  induction ht with
  | unit hΓ => cases he; exact ⟨hΓ, rfl, rfl, rfl⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨hΓ, rfl, rfl, rfl⟩ := ih he
    exact ⟨hΓ, rfl, List.Perm.eq_nil hpΔ.symm, List.Perm.eq_nil hpΩ.symm⟩
  | var | wire | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_gate {N S : Nat} {Γ Δ Ω k c A}
    (ht : HasCType N S Γ Δ Ω (.gate k c) A) :
    AllNone Γ ∧ A = .arr (qTupleTy k) (qTupleTy k) ∧ Δ = [] ∧ Ω = [] := by
  generalize he : (CTerm.gate (S := S) (N := N) k c) = M at ht
  induction ht with
  | gate _ hΓ => cases he; exact ⟨hΓ, rfl, rfl, rfl⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨hΓ, rfl, rfl, rfl⟩ := ih he
    exact ⟨hΓ, rfl, List.Perm.eq_nil hpΔ.symm, List.Perm.eq_nil hpΩ.symm⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink => cases he

theorem hasCType_inv_lam {N S : Nat} {Γ Δ Ω A₀ body A}
    (ht : HasCType N S Γ Δ Ω (.lam A₀ body) A) :
    ∃ B, A = .arr A₀ B ∧ HasCType N S (some A₀ :: Γ) Δ Ω body B := by
  generalize he : (CTerm.lam A₀ body) = M at ht
  induction ht with
  | lam h =>
    cases he
    exact ⟨_, rfl, h⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨B, rfl, h⟩ := ih he
    exact ⟨B, rfl, .perm hpΔ hpΩ h⟩
  | var | wire | unit | pair | seq | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_pair {N S : Nat} {Γ Δ Ω M₁ M₂ T}
    (ht : HasCType N S Γ Δ Ω (.pair M₁ M₂) T) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂ A B, T = .tensor A B ∧
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ A ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₂ B := by
  generalize he : (CTerm.pair M₁ M₂) = M at ht
  induction ht with
  | pair hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, _, _, rfl, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, B, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, B, rfl, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_seq {N S : Nat} {Γ Δ Ω M₁ M₂ T}
    (ht : HasCType N S Γ Δ Ω (.seq M₁ M₂) T) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂ A B, T = .seq A B ∧
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ A ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₂ B := by
  generalize he : (CTerm.seq M₁ M₂) = M at ht
  induction ht with
  | seq hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, _, _, rfl, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, B, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, B, rfl, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | pair | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_app {N S : Nat} {Γ Δ Ω A M₁ M₂ B}
    (ht : HasCType N S Γ Δ Ω (.app A M₁ M₂) B) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂,
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ (.arr A B) ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₂ A := by
  generalize he : (CTerm.app A M₁ M₂) = M at ht
  induction ht with
  | app hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | pair | seq | lam | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_letUnit {N S : Nat} {Γ Δ Ω M₁ M₂ C}
    (ht : HasCType N S Γ Δ Ω (.letUnit M₁ M₂) C) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂,
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ .one ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₂ C := by
  generalize he : (CTerm.letUnit M₁ M₂) = M at ht
  induction ht with
  | letUnit hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | pair | seq | lam | app | letPair | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_letPair {N S : Nat} {Γ Δ Ω A B M₁ M₂ C}
    (ht : HasCType N S Γ Δ Ω (.letPair A B M₁ M₂) C) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂,
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ (.tensor A B) ∧ HasCType N S (some A :: some B :: Γ₂) Δ₂ Ω₂ M₂ C := by
  generalize he : (CTerm.letPair A B M₁ M₂) = M at ht
  induction ht with
  | letPair hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letSeq
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_letSeq {N S : Nat} {Γ Δ Ω A B C₁ M K₁ K₂ T}
    (ht : HasCType N S Γ Δ Ω (.letSeq A B C₁ M K₁ K₂) T) :
    ∃ Γ₁ Γ₂ Γ₂₁ Γ₂₂ Δ₁ Δ₂ Δ₂₁ Δ₂₂ Ω₁ Ω₂ Ω₂₁ Ω₂₂ C₂, T = .seq C₁ C₂ ∧
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      SplitOpt Γ₂ Γ₂₁ Γ₂₂ ∧ List.Perm (Δ₂₁ ++ Δ₂₂) Δ₂ ∧ List.Perm (Ω₂₁ ++ Ω₂₂) Ω₂ ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M (.seq A B) ∧
      HasCType N S (some A :: Γ₂₁) Δ₂₁ Ω₂₁ K₁ C₁ ∧
      HasCType N S (some B :: Γ₂₂) Δ₂₂ Ω₂₂ K₂ C₂ := by
  generalize he : (CTerm.letSeq A B C₁ M K₁ K₂) = M₀ at ht
  induction ht with
  | letSeq hs hΔ hΩ hs₂ hΔ₂ hΩ₂ hM h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, hs, linSplit_perm_append hΔ,
      linSplit_perm_append hΩ, hs₂, linSplit_perm_append hΔ₂, linSplit_perm_append hΩ₂, hM, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, C₂, rfl,
      hs, hΔ, hΩ, hs₂, hΔ₂, hΩ₂, hM, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, C₂, rfl,
      hs, hΔ.trans hpΔ, hΩ.trans hpΩ, hs₂, hΔ₂, hΩ₂, hM, h₁, h₂⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair
  | await | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_await {N S : Nat} {Γ Δ Ω M T}
    (ht : HasCType N S Γ Δ Ω (.await M) T) :
    ∃ A B, T = .tensor A B ∧ HasCType N S Γ Δ Ω M (.seq A B) := by
  generalize he : (CTerm.await M) = M₀ at ht
  induction ht with
  | await h => cases he; exact ⟨_, _, rfl, h⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨A, B, rfl, h⟩ := ih he
    exact ⟨A, B, rfl, .perm hpΔ hpΩ h⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | assocL | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_assocL {N S : Nat} {Γ Δ Ω M T}
    (ht : HasCType N S Γ Δ Ω (.assocL M) T) :
    ∃ A B C, T = .seq A (.seq B C) ∧ HasCType N S Γ Δ Ω M (.seq (.seq A B) C) := by
  generalize he : (CTerm.assocL M) = M₀ at ht
  induction ht with
  | assocL h => cases he; exact ⟨_, _, _, rfl, h⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨A, B, C, rfl, h⟩ := ih he
    exact ⟨A, B, C, rfl, .perm hpΔ hpΩ h⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocR | interch | qif | sink | gate => cases he

theorem hasCType_inv_assocR {N S : Nat} {Γ Δ Ω M T}
    (ht : HasCType N S Γ Δ Ω (.assocR M) T) :
    ∃ A B C, T = .seq (.seq A B) C ∧ HasCType N S Γ Δ Ω M (.seq A (.seq B C)) := by
  generalize he : (CTerm.assocR M) = M₀ at ht
  induction ht with
  | assocR h => cases he; exact ⟨_, _, _, rfl, h⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨A, B, C, rfl, h⟩ := ih he
    exact ⟨A, B, C, rfl, .perm hpΔ hpΩ h⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | interch | qif | sink | gate => cases he

theorem hasCType_inv_interch {N S : Nat} {Γ Δ Ω M T}
    (ht : HasCType N S Γ Δ Ω (.interch M) T) :
    ∃ A₁ A₂ B₁ B₂, T = .seq (.tensor A₁ A₂) (.tensor B₁ B₂) ∧
      HasCType N S Γ Δ Ω M (.tensor (.seq A₁ B₁) (.seq A₂ B₂)) := by
  generalize he : (CTerm.interch M) = M₀ at ht
  induction ht with
  | interch h => cases he; exact ⟨_, _, _, _, rfl, h⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨A₁, A₂, B₁, B₂, rfl, h⟩ := ih he
    exact ⟨A₁, A₂, B₁, B₂, rfl, .perm hpΔ hpΩ h⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | qif | sink | gate => cases he

theorem hasCType_inv_qif {N S : Nat} {Γ Δ Ω C M₁ M₀ T}
    (ht : HasCType N S Γ Δ Ω (.qif C M₁ M₀) T) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₁ Ω₂ A, T = .seq A Q ∧
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧ List.Perm (Ω₁ ++ Ω₂) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ C Q ∧
      HasCType N S Γ₂ Δ₂ Ω₂ M₁ A ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₀ A := by
  generalize he : (CTerm.qif C M₁ M₀) = M at ht
  induction ht with
  | qif hs hΔ hΩ hc h₁ h₀ =>
    cases he
    exact ⟨_, _, _, _, _, _, _, rfl, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, hc, h₁, h₀⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, rfl, hs, hΔ, hΩ, hc, h₁, h₀⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A, rfl, hs, hΔ.trans hpΔ, hΩ.trans hpΩ, hc, h₁, h₀⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | sink | gate => cases he

theorem hasCType_inv_sink {N S : Nat} {Γ Δ Ω ζ M₁ M₂ A}
    (ht : HasCType N S Γ Δ Ω (.sink ζ M₁ M₂) A) :
    ∃ Γ₁ Γ₂ Δ₁ Δ₂ Ω₀ Ω₁ Ω₂,
      SplitOpt Γ Γ₁ Γ₂ ∧ List.Perm (Δ₁ ++ Δ₂) Δ ∧
      List.Perm (Ω₁ ++ Ω₂) Ω₀ ∧ List.Perm (ζ :: Ω₀) Ω ∧
      HasCType N S Γ₁ Δ₁ Ω₁ M₁ Q ∧ HasCType N S Γ₂ Δ₂ Ω₂ M₂ A := by
  generalize he : (CTerm.sink ζ M₁ M₂) = M at ht
  induction ht with
  | sink hs hΔ hΩ h₁ h₂ =>
    cases he
    exact ⟨_, _, _, _, _, _, _, hs, linSplit_perm_append hΔ, linSplit_perm_append hΩ, .refl _, h₁, h₂⟩
  | perm hpΔ hpΩ _ ih =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, h₁, h₂⟩ := ih he
    exact ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ.trans hpΔ, hΩ, hζ.trans hpΩ, h₁, h₂⟩
  | var | wire | unit | pair | seq | lam | app | letUnit | letPair | letSeq
  | await | assocL | assocR | interch | qif | gate => cases he

theorem splitOpt_nil_inv {Γ₁ Γ₂ : List (Option Ty)} (hs : SplitOpt [] Γ₁ Γ₂) :
    Γ₁ = [] ∧ Γ₂ = [] := by
  cases hs; exact ⟨rfl, rfl⟩

end TypingHelpers

end CtrlSemantics

/-! ## Locality, substitution invariance, context typing, and step soundness -/

section SoundnessProofs
variable {K : Type} [Scalar K] [GateInterp K]

omit [GateInterp K] in
theorem asum_tensor_eq (A B : Ty) (f : Asn (.tensor A B) → K) :
    asum (.tensor A B) f =
      asum A (fun α => asum B fun β => f (append α.1 β.1, append α.2 β.2)) := by
  simp only [asum, Ty.ports]
  rw [bsum_append]
  refine bsum_congr fun p₁ => ?_
  refine (bsum_congr fun p₂ => by rw [bsum_append]).trans (bsum_comm _ _ _)

omit [GateInterp K] in
theorem asum_seq_eq (A B : Ty) (f : Asn (.seq A B) → K) :
    asum (.seq A B) f =
      asum A (fun α => asum B fun β => f (append α.1 β.1, append α.2 β.2)) :=
  asum_tensor_eq A B f

theorem semTerm_wire_sink_locality {N S : Nat} :
    ∀ {Γ : List (Option Ty)} {Δ : List (Fin N)} {Ω : List (Fin S)} {M : CTerm N S} {A : Ty},
    HasCType N S Γ Δ Ω M A →
    ∀ (env : List EnvEntry) {x₁ x₂ : Basis (qs N)} {s₁ s₂ : Basis (qs S)} (β : Asn A),
    (∀ q ∈ Δ, qRead q.val x₁ = qRead q.val x₂) →
    (∀ ζ ∈ Ω, qRead ζ.val s₁ = qRead ζ.val s₂) →
    (semTerm M A env x₁ s₁ β : K) = semTerm M A env x₂ s₂ β := by
  intro Γ Δ Ω M A ht
  induction ht with
  | var | unit | gate => intro _ _ _ _ _ _ _ _; rfl
  | wire =>
    intro env x₁ x₂ s₁ s₂ β hx _
    simp only [semTerm]
    rw [hx _ (List.mem_cons_self ..)]
  | pair _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    rw [ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₂ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))]
  | seq _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    rw [ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₂ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))]
  | lam _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm, dite_true]
    exact ih _ _ hx hs
  | app _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₂ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))]
  | letUnit _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    rw [ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₂ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))]
  | letPair _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₂ _ _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))]
  | letSeq _ hΔ hΩ _ hΔ₂ hΩ₂ _ _ _ ihM ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ihM env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ)),
        ih₁ _ _ (fun q hq => hx q (linSplit_mem_right hΔ (linSplit_mem_left hΔ₂ hq)))
                (fun ζ hζ => hs ζ (linSplit_mem_right hΩ (linSplit_mem_left hΩ₂ hζ))),
        ih₂ _ _ (fun q hq => hx q (linSplit_mem_right hΔ (linSplit_mem_right hΔ₂ hq)))
                (fun ζ hζ => hs ζ (linSplit_mem_right hΩ (linSplit_mem_right hΩ₂ hζ)))]
  | await _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    exact ih env β hx hs
  | assocL _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    exact ih env _ hx hs
  | assocR _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    exact ih env _ hx hs
  | interch _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    exact ih env _ hx hs
  | qif _ hΔ hΩ _ _ _ ihc ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    rw [ihc env _ (fun q hq => hx q (linSplit_mem_left hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_left hΩ hζ))]
    congr 1
    split
    · exact ih₂ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))
    · exact ih₁ env _ (fun q hq => hx q (linSplit_mem_right hΔ hq)) (fun ζ hζ => hs ζ (linSplit_mem_right hΩ hζ))
  | sink _ hΔ hΩ _ _ ih₁ ih₂ =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    simp only [semTerm]
    rw [hs _ (List.mem_cons_self ..),
        ih₁ env _ (fun q hq => hx q (linSplit_mem_left hΔ hq))
          (fun ζ hζ => hs ζ (List.mem_cons_of_mem _ (linSplit_mem_left hΩ hζ))),
        ih₂ env β (fun q hq => hx q (linSplit_mem_right hΔ hq))
          (fun ζ hζ => hs ζ (List.mem_cons_of_mem _ (linSplit_mem_right hΩ hζ)))]
  | perm hpΔ hpΩ _ ih =>
    intro env x₁ x₂ s₁ s₂ β hx hs
    exact ih env β (fun q hq => hx q (hpΔ.mem_iff.mp hq)) (fun ζ hζ => hs ζ (hpΩ.mem_iff.mp hζ))

theorem semTerm_env_prefix_eq {N S : Nat} :
    ∀ {Γ₀ : List (Option Ty)} {Δ : List (Fin N)} {Ω : List (Fin S)} {M : CTerm N S} {A : Ty},
    HasCType N S Γ₀ Δ Ω M A →
    ∀ {P Γ : List (Option Ty)}, Γ₀ = P ++ Γ → AllNone Γ →
    ∀ (env₁ env₂ : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (β : Asn A),
    (∀ k < P.length, env₁[k]? = env₂[k]?) →
    (semTerm M A env₁ x s β : K) = semTerm M A env₂ x s β := by
  intro Γ₀ Δ Ω M A ht
  induction ht with
  | var hs =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    have hlt := singleVarCtx_lt_of_allNone hs hΓ
    simp only [semTerm, hagree _ hlt]
  | wire | unit | gate =>
    intro P Γ _ _ env₁ env₂ _ _ _ _; rfl
  | pair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    rw [ih₁ rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ rfl h2 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₂ ▸ hk))]
  | seq hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    rw [ih₁ rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ rfl h2 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₂ ▸ hk))]
  | lam _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    simp only [semTerm, dite_true]
    refine ih (P := _ :: P) rfl hΓ (_ :: env₁) (_ :: env₂) x s _ fun k hk => ?_
    cases k with
    | zero => rfl
    | succ k' => exact hagree k' (Nat.lt_of_succ_lt_succ hk)
  | app hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ih₁ rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ rfl h2 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₂ ▸ hk))]
  | letUnit hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    rw [ih₁ rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ rfl h2 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₂ ▸ hk))]
  | letPair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ih₁ rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ (P := some _ :: some _ :: P₂) rfl h2 (_ :: _ :: env₁) (_ :: _ :: env₂) x s β fun k hk => ?_]
    cases k with
    | zero => rfl
    | succ k' =>
      cases k' with
      | zero => rfl
      | succ k'' => exact hagree k'' (by simp only [List.length_cons] at hk; omega)
  | letSeq hs _ _ hs₂ _ _ _ _ _ ihM ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    obtain ⟨P₂₁, P₂₂, Γ₂₁', Γ₂₂', rfl, rfl, hP₂, _, h21, h22⟩ := splitOpt_append_allNone hs₂ h2
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    have hl₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
    have hl₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
    simp only [semTerm]
    apply asum_congr
    intro α
    rw [ihM rfl h1 env₁ env₂ _ _ _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₁ (P := some _ :: P₂₁) rfl h21 (_ :: env₁) (_ :: env₂) x s _ (fun k hk => by
          cases k with | zero => rfl | succ k' => exact hagree k' (by simp only [List.length_cons] at hk; omega)),
        ih₂ (P := some _ :: P₂₂) rfl h22 (_ :: env₁) (_ :: env₂) x s _ (fun k hk => by
          cases k with | zero => rfl | succ k' => exact hagree k' (by simp only [List.length_cons] at hk; omega))]
  | await _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    simp only [semTerm]
    exact ih e hΓ env₁ env₂ x s β hagree
  | assocL _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    simp only [semTerm]
    exact ih e hΓ env₁ env₂ x s _ hagree
  | assocR _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    simp only [semTerm]
    exact ih e hΓ env₁ env₂ x s _ hagree
  | interch _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    simp only [semTerm]
    exact ih e hΓ env₁ env₂ x s _ hagree
  | qif hs _ _ _ _ _ ihc ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    rw [ihc rfl h1 env₁ env₂ x s _ (fun k hk => hagree k (hl₁ ▸ hk))]
    congr 1
    split
    · exact ih₂ rfl h2 env₁ env₂ x s _ (fun k hk => hagree k (hl₂ ▸ hk))
    · exact ih₁ rfl h2 env₁ env₂ x s _ (fun k hk => hagree k (hl₂ ▸ hk))
  | sink hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    subst e
    obtain ⟨P₁, P₂, Γ₁', Γ₂', rfl, rfl, hP, _, h1, h2⟩ := splitOpt_append_allNone hs hΓ
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [semTerm]
    rw [ih₁ rfl h1 env₁ env₂ x s _ (fun k hk => hagree k (hl₁ ▸ hk)),
        ih₂ rfl h2 env₁ env₂ x s _ (fun k hk => hagree k (hl₂ ▸ hk))]
  | perm _ _ _ ih =>
    intro P Γ e hΓ env₁ env₂ x s β hagree
    exact ih e hΓ env₁ env₂ x s β hagree

theorem semTerm_closed_env {N S : Nat} {Δ : List (Fin N)} {Ω : List (Fin S)}
    {M : CTerm N S} {A : Ty} (ht : HasCType N S [] Δ Ω M A)
    (env : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (β : Asn A) :
    (semTerm M A env x s β : K) = semTerm M A [] x s β :=
  semTerm_env_prefix_eq ht (P := []) (Γ := []) rfl trivial env [] x s β
    (fun _ hk => absurd hk (Nat.not_lt_zero _))

theorem semTerm_subst_none {N S : Nat} (M : CTerm N S) :
    ∀ {Γ Δ Ω K_t C}, HasCType N S Γ Δ Ω K_t C →
    ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ none :: Γ₀ →
    ∀ (e_ins : EnvEntry) (env : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (γ : Asn C),
    P.length ≤ env.length →
    (semTerm (K_t.subst P.length M) C env x s γ : K) =
      semTerm K_t C (insertAt P.length e_ins env) x s γ := by
  intro Γ Δ Ω K_t C ht
  induction ht generalizing M with
  | var hs =>
    rename_i Γ_v k_idx A_v
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨hne, _⟩ := singleVarCtx_drop_none hs
    simp only [CTerm.subst, hne, ite_false]
    by_cases hlt : k_idx < P.length
    · simp only [hlt, ite_true, semTerm, getElem?_insertAt_lt hlt hle]
    · have hgt : P.length < k_idx := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) (Ne.symm hne)
      simp only [hlt, ite_false, semTerm]
      have hget := getElem?_insertAt_gt (e := e_ins) (env := env) hgt hle
      rw [hget]
  | wire | unit | gate =>
    intro _ _ _ _ _ _ _ _ _; rfl
  | pair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    have h1 := ih₁ M e₁ e_ins env x s ((split γ.1).1, (split γ.2).1) (hl₁ ▸ hle)
    have h2 := ih₂ M e₂ e_ins env x s ((split γ.1).2, (split γ.2).2) (hl₂ ▸ hle)
    simp only [hl₁, hl₂] at h1 h2
    simp only [CTerm.subst, semTerm, h1, h2]
  | seq hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    have h1 := ih₁ M e₁ e_ins env x s ((split γ.1).1, (split γ.2).1) (hl₁ ▸ hle)
    have h2 := ih₂ M e₂ e_ins env x s ((split γ.1).2, (split γ.2).2) (hl₂ ▸ hle)
    simp only [hl₁, hl₂] at h1 h2
    simp only [CTerm.subst, semTerm, h1, h2]
  | lam _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    simp only [CTerm.subst, semTerm, dite_true]
    exact ih (M.shift 0) (P := _ :: P) rfl e_ins (_ :: env) x s _ (Nat.succ_le_succ hle)
  | app hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    apply asum_congr; intro α
    have h1 := ih₁ M e₁ e_ins env x s (append α.2 γ.1, append α.1 γ.2) (hl₁ ▸ hle)
    have h2 := ih₂ M e₂ e_ins env x s α (hl₂ ▸ hle)
    simp only [hl₁, hl₂] at h1 h2
    rw [h1, h2]
  | letUnit hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    have h1 := ih₁ M e₁ e_ins env x s ((), ()) (hl₁ ▸ hle)
    have h2 := ih₂ M e₂ e_ins env x s γ (hl₂ ▸ hle)
    simp only [hl₁, hl₂] at h1 h2
    simp only [CTerm.subst, semTerm, h1, h2]
  | letPair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    apply asum_congr; intro α
    have h1 := ih₁ M e₁ e_ins env x s α (hl₁ ▸ hle)
    have h2 := ih₂ ((M.shift 0).shift 0) (P := some _ :: some _ :: P₂) (by rw [e₂]; rfl)
      e_ins (⟨_, ((split α.1).1, (split α.2).1)⟩ :: ⟨_, ((split α.1).2, (split α.2).2)⟩ :: env)
      x s γ (by simp only [List.length_cons]; omega)
    simp only [hl₁, hl₂, List.length_cons, insertAt] at h1 h2
    rw [h1, h2]
  | letSeq hs _ _ hs₂ _ _ _ _ _ ihM ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    subst e₂
    obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, e₂₁, e₂₂, hP₂, _⟩ := splitOpt_append_none hs₂
    have hl₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
    have hl₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
    simp only [CTerm.subst, semTerm]
    apply asum_congr; intro α
    have hM := ihM M e₁ e_ins env x s α (hl₁ ▸ hle)
    have h1 := ih₁ (M.shift 0) (P := some _ :: P₂₁) (by rw [e₂₁]; rfl) e_ins
      (⟨_, ((split α.1).1, (split α.2).1)⟩ :: env) x s ((split γ.1).1, (split γ.2).1)
      (by simp only [List.length_cons]; omega)
    have h2 := ih₂ (M.shift 0) (P := some _ :: P₂₂) (by rw [e₂₂]; rfl) e_ins
      (⟨_, ((split α.1).2, (split α.2).2)⟩ :: env) x s ((split γ.1).2, (split γ.2).2)
      (by simp only [List.length_cons]; omega)
    simp only [hl₁, hl₂, hl₂₁, hl₂₂, List.length_cons, insertAt] at hM h1 h2
    rw [hM, h1, h2]
  | await _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih M e e_ins env x s γ hle
  | assocL _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih M e e_ins env x s _ hle
  | assocR _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih M e e_ins env x s _ hle
  | interch _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih M e e_ins env x s _ hle
  | qif hs _ _ _ _ _ ihc ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    have hc := ihc M e₁ e_ins env x s ((split γ.1).2, ()) (hl₁ ▸ hle)
    have h2 := ih₂ M e₂ e_ins env x s ((split γ.1).1, (split γ.2).1) (hl₂ ▸ hle)
    have h1 := ih₁ M e₂ e_ins env x s ((split γ.1).1, (split γ.2).1) (hl₂ ▸ hle)
    simp only [hl₁, hl₂] at hc h2 h1
    simp only [CTerm.subst, semTerm, hc]
    congr 1
    split <;> assumption
  | sink hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e e_ins env x s γ hle
    subst e
    obtain ⟨P₁, P₂, _, _, e₁, e₂, hP, _⟩ := splitOpt_append_none hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rw [← hl₁, ih₁ M e₁ e_ins env x s _ (hl₁ ▸ hle), hl₁,
        ← hl₂, ih₂ M e₂ e_ins env x s _ (hl₂ ▸ hle), hl₂]
  | perm _ _ _ ih =>
    intro P Γ₀ e e_ins env x s γ hle
    exact ih M e e_ins env x s γ hle

theorem semTerm_subst_some {N S : Nat} {Δ_M : List (Fin N)} {Ω_M : List (Fin S)}
    {M : CTerm N S} {B : Ty} (hM : HasCType N S [] Δ_M Ω_M M B) :
    ∀ {Γ Δ_K Ω_K K_t T_out}, HasCType N S Γ Δ_K Ω_K K_t T_out →
    ∀ {P Γ₀ : List (Option Ty)}, Γ = P ++ some B :: Γ₀ →
    ∀ (env : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (γ : Asn T_out),
    P.length ≤ env.length →
    (semTerm (K_t.subst P.length M) T_out env x s γ : K) =
      asum B (fun α => semTerm M B [] x s α * semTerm K_t T_out (insertAt P.length ⟨B, α⟩ env) x s γ) := by
  have hshift : M.shift 0 = M := HasCType_shift_eq_self hM 0 (Nat.le_refl 0)
  intro Γ Δ_K Ω_K K_t T_out ht
  induction ht with
  | var hs =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨rfl, hk, _, _⟩ := singleVarCtx_at_some hs
    simp only [CTerm.subst, hk, ite_true, semTerm]
    rw [semTerm_closed_env hM env x s γ]
    have hsum : asum B (fun α : Asn B => (semTerm M B [] x s α : K) *
        match (insertAt P.length (⟨B, α⟩ : EnvEntry) env)[P.length]? with
        | some ⟨T, α'⟩ => if h : T = B then if γ = h ▸ α' then 1 else 0 else 0
        | none => 0) =
        asum B (fun α : Asn B => if γ = α then semTerm M B [] x s α else 0) := by
      apply asum_congr; intro α
      rw [getElem?_insertAt_eq hle]
      simp only [dite_true]
      by_cases hγ : γ = α
      · subst hγ; simp
      · simp [hγ]
    rw [hsum, asum_ite_eq']
  | wire hΓ | unit hΓ | gate _ hΓ =>
    intro P Γ₀ e _ _ _ _ _
    subst e; exfalso; rw [allNone_append] at hΓ; exact hΓ.2
  | pair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hl₁, ih₁ rfl env x s _ (hl₁ ▸ hle), hl₁, asum_mul_right]
      apply asum_congr; intro α
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, α⟩ env x s ((split γ.1).2, (split γ.2).2) (hl₂ ▸ hle)
      rw [hl₂] at hsn
      rw [← hsn]; grind
    · rw [← hl₂, ih₂ rfl env x s _ (hl₂ ▸ hle), hl₂, asum_mul_left]
      apply asum_congr; intro α
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, α⟩ env x s ((split γ.1).1, (split γ.2).1) (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [← hsn]; grind
  | seq hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hl₁, ih₁ rfl env x s _ (hl₁ ▸ hle), hl₁, asum_mul_right]
      apply asum_congr; intro α
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, α⟩ env x s ((split γ.1).2, (split γ.2).2) (hl₂ ▸ hle)
      rw [hl₂] at hsn
      rw [← hsn]; grind
    · rw [← hl₂, ih₂ rfl env x s _ (hl₂ ▸ hle), hl₂, asum_mul_left]
      apply asum_congr; intro α
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, α⟩ env x s ((split γ.1).1, (split γ.2).1) (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [← hsn]; grind
  | lam _ ih =>
    intro P Γ₀ e env x s γ hle
    subst e
    simp only [CTerm.subst, hshift, semTerm, dite_true]
    exact ih (P := _ :: P) rfl (_ :: env) x s _ (Nat.succ_le_succ hle)
  | app hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
      refine asum_congr fun α₀ => ?_
      rw [← hl₁, ih₁ rfl env x s (append α₀.2 γ.1, append α₀.1 γ.2) (hl₁ ▸ hle), asum_mul_right]
      refine asum_congr fun β => ?_
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, β⟩ env x s α₀ (hl₂ ▸ hle)
      rw [hl₂] at hsn
      rw [hl₁, hsn]; grind
    · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
      refine asum_congr fun α₀ => ?_
      rw [← hl₂, ih₂ rfl env x s α₀ (hl₂ ▸ hle), asum_mul_left]
      refine asum_congr fun β => ?_
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, β⟩ env x s (append α₀.2 γ.1, append α₀.1 γ.2) (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [hl₂, hsn]; grind
  | letUnit hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hl₁, ih₁ rfl env x s _ (hl₁ ▸ hle), hl₁, asum_mul_right]
      apply asum_congr; intro β
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, β⟩ env x s γ (hl₂ ▸ hle)
      rw [hl₂] at hsn
      rw [← hsn]; grind
    · rw [← hl₂, ih₂ rfl env x s _ (hl₂ ▸ hle), hl₂, asum_mul_left]
      apply asum_congr; intro β
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, β⟩ env x s ((), ()) (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [hsn]; grind
  | letPair hs _ _ _ _ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, hshift, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
      refine asum_congr fun α₀ => ?_
      rw [← hl₁, ih₁ rfl env x s α₀ (hl₁ ▸ hle), asum_mul_right]
      refine asum_congr fun β => ?_
      have hsn := semTerm_subst_none (K := K) ((M.shift 0).shift 0) ‹_› (P := some _ :: some _ :: P₂) rfl
        ⟨B, β⟩ (⟨_, ((split α₀.1).1, (split α₀.2).1)⟩ :: ⟨_, ((split α₀.1).2, (split α₀.2).2)⟩ :: env)
        x s γ (by simp only [List.length_cons]; omega)
      simp only [hshift, hl₂, List.length_cons, insertAt] at hsn
      rw [hl₁, hsn]; grind
    · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
      refine asum_congr fun α₀ => ?_
      have h2 := ih₂ (P := some _ :: some _ :: P₂) rfl
        (⟨_, ((split α₀.1).1, (split α₀.2).1)⟩ :: ⟨_, ((split α₀.1).2, (split α₀.2).2)⟩ :: env)
        x s γ (by simp only [List.length_cons]; omega)
      simp only [hl₂, List.length_cons, insertAt] at h2
      rw [h2, asum_mul_left]
      refine asum_congr fun β => ?_
      have hsn := semTerm_subst_none (K := K) M ‹_› rfl ⟨B, β⟩ env x s α₀ (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [hsn]; grind
  | letSeq hs _ _ hs₂ _ _ hM_t hK₁ hK₂ ihM ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, hshift, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, e₂₁, e₂₂, hP₂, _⟩ := splitOpt_append_none hs₂
      have hl₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
      have hl₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
      rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
      refine asum_congr fun α₀ => ?_
      rw [← hl₁, ihM rfl env x s α₀ (hl₁ ▸ hle), hl₁, asum_mul_right]
      refine asum_congr fun β => ?_
      have hsn1 := semTerm_subst_none (K := K) (M.shift 0) hK₁ (P := some _ :: P₂₁) (by rw [e₂₁]; rfl)
        ⟨B, β⟩ (⟨_, ((split α₀.1).1, (split α₀.2).1)⟩ :: env) x s ((split γ.1).1, (split γ.2).1)
        (by simp only [List.length_cons]; omega)
      have hsn2 := semTerm_subst_none (K := K) (M.shift 0) hK₂ (P := some _ :: P₂₂) (by rw [e₂₂]; rfl)
        ⟨B, β⟩ (⟨_, ((split α₀.1).2, (split α₀.2).2)⟩ :: env) x s ((split γ.1).2, (split γ.2).2)
        (by simp only [List.length_cons]; omega)
      simp only [hshift, hl₂, hl₂₁, hl₂₂, List.length_cons, insertAt] at hsn1 hsn2
      rw [hsn1, hsn2]; grind
    · obtain ⟨P₂₁, P₂₂, Γ₂₁, Γ₂₂, hP₂, _, hLR₂⟩ := splitOpt_append_some hs₂
      have hl₂₁ : P₂₁.length = P₂.length := (splitOpt_length hP₂).1
      have hl₂₂ : P₂₂.length = P₂.length := (splitOpt_length hP₂).2
      rcases hLR₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
        refine asum_congr fun α₀ => ?_
        have h1' := ih₁ (P := some _ :: P₂₁) rfl
          (⟨_, ((split α₀.1).1, (split α₀.2).1)⟩ :: env) x s ((split γ.1).1, (split γ.2).1)
          (by simp only [List.length_cons]; omega)
        simp only [hl₂, hl₂₁, List.length_cons, insertAt] at h1'
        rw [h1', asum_mul_right, asum_mul_left]
        refine asum_congr fun β => ?_
        have hsnM := semTerm_subst_none (K := K) M hM_t rfl ⟨B, β⟩ env x s α₀ (hl₁ ▸ hle)
        have hsn2 := semTerm_subst_none (K := K) (M.shift 0) hK₂ (P := some _ :: P₂₂) rfl ⟨B, β⟩
          (⟨_, ((split α₀.1).2, (split α₀.2).2)⟩ :: env) x s ((split γ.1).2, (split γ.2).2)
          (by simp only [List.length_cons]; omega)
        simp only [hl₁] at hsnM
        simp only [hshift, hl₂, hl₂₂, List.length_cons, insertAt] at hsn2
        rw [hsnM, hsn2]; grind
      · rw [asum_congr (fun β => asum_mul_left _ _ _), asum_comm]
        refine asum_congr fun α₀ => ?_
        have h2' := ih₂ (P := some _ :: P₂₂) rfl
          (⟨_, ((split α₀.1).2, (split α₀.2).2)⟩ :: env) x s ((split γ.1).2, (split γ.2).2)
          (by simp only [List.length_cons]; omega)
        simp only [hl₂, hl₂₂, List.length_cons, insertAt] at h2'
        rw [h2', asum_mul_left, asum_mul_left]
        refine asum_congr fun β => ?_
        have hsnM := semTerm_subst_none (K := K) M hM_t rfl ⟨B, β⟩ env x s α₀ (hl₁ ▸ hle)
        have hsn1 := semTerm_subst_none (K := K) (M.shift 0) hK₁ (P := some _ :: P₂₁) rfl ⟨B, β⟩
          (⟨_, ((split α₀.1).1, (split α₀.2).1)⟩ :: env) x s ((split γ.1).1, (split γ.2).1)
          (by simp only [List.length_cons]; omega)
        simp only [hl₁] at hsnM
        simp only [hshift, hl₂, hl₂₁, List.length_cons, insertAt] at hsn1
        rw [hsnM, hsn1]; grind
  | await _ ih =>
    intro P Γ₀ e env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih e env x s γ hle
  | assocL _ ih =>
    intro P Γ₀ e env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih e env x s _ hle
  | assocR _ ih =>
    intro P Γ₀ e env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih e env x s _ hle
  | interch _ ih =>
    intro P Γ₀ e env x s γ hle
    simp only [CTerm.subst, semTerm]
    exact ih e env x s _ hle
  | qif hs _ _ hc h₁ h₀ ihc ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hl₁, ihc rfl env x s _ (hl₁ ▸ hle), hl₁, asum_mul_right]
      apply asum_congr; intro β
      have hsn2 := semTerm_subst_none (K := K) M h₀ rfl ⟨B, β⟩ env x s ((split γ.1).1, (split γ.2).1) (hl₂ ▸ hle)
      have hsn1 := semTerm_subst_none (K := K) M h₁ rfl ⟨B, β⟩ env x s ((split γ.1).1, (split γ.2).1) (hl₂ ▸ hle)
      rw [hl₂] at hsn2 hsn1
      split
      · rw [← hsn2]; grind
      · rw [← hsn1]; grind
    · by_cases hbit : (split γ.1).2.1 = 0
      · simp only [hbit, ite_true]
        rw [← hl₂, ih₂ rfl env x s _ (hl₂ ▸ hle), hl₂, asum_mul_left]
        apply asum_congr; intro β
        have hsn := semTerm_subst_none (K := K) M hc rfl ⟨B, β⟩ env x s ((split γ.1).2, ()) (hl₁ ▸ hle)
        rw [hl₁] at hsn
        rw [hsn]; grind
      · simp only [hbit, ite_false]
        rw [← hl₂, ih₁ rfl env x s _ (hl₂ ▸ hle), hl₂, asum_mul_left]
        apply asum_congr; intro β
        have hsn := semTerm_subst_none (K := K) M hc rfl ⟨B, β⟩ env x s ((split γ.1).2, ()) (hl₁ ▸ hle)
        rw [hl₁] at hsn
        rw [hsn]; grind
  | sink hs _ _ h₁ h₂ ih₁ ih₂ =>
    intro P Γ₀ e env x s γ hle
    subst e
    obtain ⟨P₁, P₂, Γ₁, Γ₂, hP, _, hLR⟩ := splitOpt_append_some hs
    have hl₁ : P₁.length = P.length := (splitOpt_length hP).1
    have hl₂ : P₂.length = P.length := (splitOpt_length hP).2
    simp only [CTerm.subst, semTerm]
    rcases hLR with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [← hl₁, ih₁ rfl env x s _ (hl₁ ▸ hle), hl₁, asum_mul_right]
      apply asum_congr; intro β
      have hsn := semTerm_subst_none (K := K) M h₂ rfl ⟨B, β⟩ env x s γ (hl₂ ▸ hle)
      rw [hl₂] at hsn
      rw [← hsn]; grind
    · rw [← hl₂, ih₂ rfl env x s γ (hl₂ ▸ hle), hl₂, asum_mul_left]
      apply asum_congr; intro β
      have hsn := semTerm_subst_none (K := K) M h₁ rfl ⟨B, β⟩ env x s
        ((qRead (n := S) ‹Fin S›.val s, ()), ()) (hl₁ ▸ hle)
      rw [hl₁] at hsn
      rw [← hsn]; grind
  | perm _ _ _ ih =>
    intro P Γ₀ e env x s γ hle
    exact ih e env x s γ hle

theorem semTerm_subst0 {N S : Nat} {Δ_M Δ_K : List (Fin N)} {Ω_M Ω_K : List (Fin S)}
    {M K_t : CTerm N S} {B C : Ty}
    (hM : HasCType N S [] Δ_M Ω_M M B) (hK : HasCType N S [some B] Δ_K Ω_K K_t C)
    (env : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (γ : Asn C) :
    (semTerm (K_t.subst0 M) C env x s γ : K) =
      asum B (fun α => semTerm M B [] x s α * semTerm K_t C (⟨B, α⟩ :: env) x s γ) :=
  semTerm_subst_some hM hK (P := []) (Γ₀ := []) rfl env x s γ (Nat.zero_le _)

theorem semTerm_substPair {N S : Nat} {Δ₁ Δ₂ Δ_K : List (Fin N)} {Ω₁ Ω₂ Ω_K : List (Fin S)}
    {V₁ V₂ K_t : CTerm N S} {A B C : Ty}
    (hV₁ : HasCType N S [] Δ₁ Ω₁ V₁ A) (hV₂ : HasCType N S [] Δ₂ Ω₂ V₂ B)
    (hK : HasCType N S [some A, some B] Δ_K Ω_K K_t C)
    (x : Basis (qs N)) (s : Basis (qs S)) (γ : Asn C) :
    (semTerm (K_t.substPair V₁ V₂) C [] x s γ : K) =
      asum (.tensor A B) fun α =>
        (semTerm V₁ A [] x s ((split α.1).1, (split α.2).1) *
         semTerm V₂ B [] x s ((split α.1).2, (split α.2).2)) *
        semTerm K_t C [⟨A, ((split α.1).1, (split α.2).1)⟩,
          ⟨B, ((split α.1).2, (split α.2).2)⟩] x s γ := by
  have hK1 := hasCType_subst_closed hV₁ hK (P := []) (Γ₀ := [some B]) rfl
  simp only [List.length_nil] at hK1
  rw [CTerm.substPair, semTerm_subst0 hV₂ hK1 [] x s γ]
  have hrow : ∀ β : Asn B, (semTerm V₂ B [] x s β : K) *
      semTerm (K_t.subst 0 V₁) C [⟨B, β⟩] x s γ =
      asum A fun α => (semTerm V₁ A [] x s α * semTerm V₂ B [] x s β) *
        semTerm K_t C [⟨A, α⟩, ⟨B, β⟩] x s γ := by
    intro β
    have hsub := semTerm_subst_some (K := K) hV₁ hK (P := []) (Γ₀ := [some B]) rfl [⟨B, β⟩] x s γ (Nat.zero_le _)
    simp only [List.length_nil, insertAt] at hsub
    rw [hsub, asum_mul_left]
    apply asum_congr; intro α
    grind
  rw [asum_congr hrow, asum_comm, asum_tensor_eq]
  apply asum_congr; intro α
  apply asum_congr; intro β
  simp only [Basis.split_append]

end SoundnessProofs

/-! ## Wire tuples, ground values, sink prefixes, and subject reduction -/

section TypingPreservation
variable {K : Type} [Scalar K] [GateInterp K]

theorem hasCType_cWireTuple_aux {N S : Nat} : ∀ (ws : List (Fin N)) {Γ Δ Ω A},
    HasCType N S Γ Δ Ω (cWireTuple (S := S) ws) A →
    A = qTupleTy ws.length ∧ List.Perm Δ ws ∧ Ω = []
  | [], _, _, _, _, ht => by
    obtain ⟨_, rfl, rfl, rfl⟩ := hasCType_inv_unit ht
    exact ⟨rfl, .nil, rfl⟩
  | [q], _, _, _, _, ht => by
    obtain ⟨_, rfl, hp, rfl⟩ := hasCType_inv_wire ht
    exact ⟨rfl, hp.symm, rfl⟩
  | q :: q' :: qs, _, _, _, _, ht => by
    obtain ⟨_, _, Δ₁, Δ₂, Ω₁, Ω₂, A₁, A₂, rfl, _, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_pair ht
    obtain ⟨_, rfl, hp₁, rfl⟩ := hasCType_inv_wire h₁
    obtain ⟨rfl, hp₂, rfl⟩ := hasCType_cWireTuple_aux (q' :: qs) h₂
    refine ⟨rfl, ?_, List.Perm.eq_nil hΩ.symm⟩
    exact hΔ.symm.trans (hp₁.symm.append hp₂)

theorem hasCType_cWireTuple {N S : Nat} {V : CTerm N S} {ws : List (Fin N)}
    {Γ : List (Option Ty)} {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty}
    (hw : cWireTuple? V = some ws) (ht : HasCType N S Γ Δ Ω V A) :
    A = qTupleTy ws.length ∧ List.Perm Δ ws ∧ Ω = [] := by
  have heq : cWireTuple (S := S) ws = V := cWireTuple_of_cWireTuple? hw
  rw [← heq] at ht
  exact hasCType_cWireTuple_aux ws ht

theorem hasCType_ground_wires {N S : Nat} : ∀ {V : CTerm N S} {ws : List (Fin N)}
    {Γ : List (Option Ty)} {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty},
    cGroundWires? V = some ws → HasCType N S Γ Δ Ω V A → List.Perm Δ ws ∧ Ω = []
  | .wire q, ws, _, Δ, Ω, _, hw, ht => by
    simp only [cGroundWires?] at hw
    cases hw
    obtain ⟨_, _, hp, rfl⟩ := hasCType_inv_wire ht
    exact ⟨hp.symm, rfl⟩
  | .unit, ws, _, Δ, Ω, _, hw, ht => by
    simp only [cGroundWires?] at hw
    cases hw
    obtain ⟨_, _, rfl, rfl⟩ := hasCType_inv_unit ht
    exact ⟨.nil, rfl⟩
  | .pair M₁ M₂, ws, _, Δ, Ω, _, hw, ht => by
    simp only [cGroundWires?] at hw
    cases h₁ : cGroundWires? M₁ with
    | none => simp [h₁] at hw
    | some w₁ =>
      cases h₂ : cGroundWires? M₂ with
      | none => simp [h₁, h₂] at hw
      | some w₂ =>
        simp only [h₁, h₂] at hw; cases hw
        obtain ⟨_, _, Δ₁, Δ₂, Ω₁, Ω₂, _, _, _, _, hΔ, hΩ, hm₁, hm₂⟩ := hasCType_inv_pair ht
        obtain ⟨hp₁, rfl⟩ := hasCType_ground_wires h₁ hm₁
        obtain ⟨hp₂, rfl⟩ := hasCType_ground_wires h₂ hm₂
        exact ⟨hΔ.symm.trans (hp₁.append hp₂), List.Perm.eq_nil hΩ.symm⟩
  | .seq M₁ M₂, ws, _, Δ, Ω, _, hw, ht => by
    simp only [cGroundWires?] at hw
    cases h₁ : cGroundWires? M₁ with
    | none => simp [h₁] at hw
    | some w₁ =>
      cases h₂ : cGroundWires? M₂ with
      | none => simp [h₁, h₂] at hw
      | some w₂ =>
        simp only [h₁, h₂] at hw; cases hw
        obtain ⟨_, _, Δ₁, Δ₂, Ω₁, Ω₂, _, _, _, _, hΔ, hΩ, hm₁, hm₂⟩ := hasCType_inv_seq ht
        obtain ⟨hp₁, rfl⟩ := hasCType_ground_wires h₁ hm₁
        obtain ⟨hp₂, rfl⟩ := hasCType_ground_wires h₂ hm₂
        exact ⟨hΔ.symm.trans (hp₁.append hp₂), List.Perm.eq_nil hΩ.symm⟩
  | .var _, _, _, _, _, _, hw, _ | .lam .., _, _, _, _, _, hw, _
  | .app .., _, _, _, _, _, hw, _ | .letUnit .., _, _, _, _, _, hw, _
  | .letPair .., _, _, _, _, _, hw, _ | .letSeq .., _, _, _, _, _, hw, _
  | .await _, _, _, _, _, _, hw, _ | .assocL _, _, _, _, _, _, hw, _
  | .assocR _, _, _, _, _, _, hw, _ | .interch _, _, _, _, _, _, hw, _
  | .qif .., _, _, _, _, _, hw, _ | .sink .., _, _, _, _, _, hw, _
  | .gate .., _, _, _, _, _, hw, _ => by
    simp [cGroundWires?] at hw

theorem hasCType_wrapSinks_inv {N S : Nat} :
    ∀ (sk : List (Fin S × Fin N)) {Δ : List (Fin N)} {Ω : List (Fin S)} {V : CTerm N S} {A : Ty},
    HasCType N S [] Δ Ω (wrapSinks sk V) A →
    ∃ Δ_V Ω_V, List.Perm (sk.map Prod.snd ++ Δ_V) Δ ∧
      List.Perm (sk.map Prod.fst ++ Ω_V) Ω ∧
      HasCType N S [] Δ_V Ω_V V A
  | [], Δ, Ω, V, A, ht => ⟨Δ, Ω, .refl _, .refl _, ht⟩
  | (ζ, q) :: rest, Δ, Ω, V, A, ht => by
    simp only [wrapSinks] at ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, hw, hrest⟩ := hasCType_inv_sink ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, _, hq, rfl⟩ := hasCType_inv_wire hw
    obtain ⟨Δ_V, Ω_V, hΔ', hΩ', hV⟩ := hasCType_wrapSinks_inv rest hrest
    refine ⟨Δ_V, Ω_V, ?_, ?_, hV⟩
    · simp only [List.map_cons, List.cons_append]
      exact (List.Perm.cons q hΔ').trans ((hq.append_right Δ₂).trans hΔ)
    · simp only [List.map_cons, List.cons_append]
      exact (List.Perm.cons ζ (hΩ'.trans hΩ)).trans hζ

theorem hasCType_wrapSinks_mk {N S : Nat} :
    ∀ (sk : List (Fin S × Fin N)) {Δ_V : List (Fin N)} {Ω_V : List (Fin S)} {V : CTerm N S} {A : Ty},
    HasCType N S [] Δ_V Ω_V V A →
    HasCType N S [] (sk.map Prod.snd ++ Δ_V) (sk.map Prod.fst ++ Ω_V) (wrapSinks sk V) A
  | [], _, _, _, _, ht => ht
  | (ζ, q) :: rest, Δ_V, Ω_V, V, A, ht => by
    simp only [wrapSinks, List.map_cons, List.cons_append]
    exact .sink .nil (.left (linSplit_append [] _)) (linSplit_append [] _) (.wire trivial)
      (hasCType_wrapSinks_mk rest ht)

theorem hasCType_wrapSinks_ground_seq {N S : Nat}
    {sk : List (Fin S × Fin N)} {V : CTerm N S} {b : List (Fin N)}
    {Δ_m : List (Fin N)} {Ω_m : List (Fin S)} {A : Ty} {q : Fin N}
    (ht : HasCType N S [] Δ_m Ω_m (wrapSinks sk V) A)
    (hb : cGroundWires? V = some b) :
    List.Perm (sk.map Prod.snd ++ b) Δ_m ∧
    HasCType N S [] (Δ_m ++ [q]) Ω_m (wrapSinks sk (.seq V (.wire q))) (.seq A Q) := by
  obtain ⟨Δ_V, Ω_V, hΔ, hΩ, hV⟩ := hasCType_wrapSinks_inv sk ht
  obtain ⟨hb_perm, rfl⟩ := hasCType_ground_wires hb hV
  have hp : List.Perm (sk.map Prod.snd ++ b) Δ_m :=
    (List.Perm.append_left _ hb_perm.symm).trans hΔ
  refine ⟨hp, .perm (hΔ.append_right [q]) hΩ ?_⟩
  have hseq : HasCType N S [] (Δ_V ++ [q]) [] (.seq V (.wire q)) (.seq A Q) :=
    .seq .nil (linSplit_append Δ_V [q]) .nil hV (.wire trivial)
  have hmk := hasCType_wrapSinks_mk sk hseq
  simpa only [List.append_assoc] using hmk

theorem wrapSinks_stripSinks_eq {N S : Nat} (M : CTerm N S) :
    wrapSinks (stripSinks M).1 (stripSinks M).2 = M :=
  wrapSinks_stripSinks M

theorem hasCType_stripSinks_ground_seq {N S : Nat}
    {M : CTerm N S} {b : List (Fin N)}
    {Δ_m : List (Fin N)} {Ω_m : List (Fin S)} {A : Ty} (q : Fin N)
    (ht : HasCType N S [] Δ_m Ω_m M A)
    (hb : cGroundWires? (stripSinks M).2 = some b) :
    List.Perm ((stripSinks M).1.map Prod.snd ++ b) Δ_m ∧
    HasCType N S [] (Δ_m ++ [q]) Ω_m
      (wrapSinks (stripSinks M).1 (.seq (stripSinks M).2 (.wire q))) (.seq A Q) := by
  have ht' : HasCType N S [] Δ_m Ω_m (wrapSinks (stripSinks M).1 (stripSinks M).2) A := by
    rw [wrapSinks_stripSinks_eq]; exact ht
  exact hasCType_wrapSinks_ground_seq ht' hb

theorem ctrlCtx_typing_replace {N S : Nat} :
    ∀ {c : List (Fin N × Bool)} (E : CtrlCtx N S c)
      {Δ : List (Fin N)} {Ω : List (Fin S)} {R R' : CTerm N S} {A : Ty},
    HasCType N S [] Δ Ω (E.plug R) A →
    (∀ {Δ_R Ω_R B}, HasCType N S [] Δ_R Ω_R R B → HasCType N S [] Δ_R Ω_R R' B) →
    HasCType N S [] Δ Ω (E.plug R') A
  | _, .hole, _, _, _, _, _, ht, hpres => hpres ht
  | _, .ctx1 f E, _, _, R, R', _, ht, hpres => by
    cases f with
    | appL A₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.app .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | appR A₀ M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.app .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        h₁ (ctrlCtx_typing_replace E h₂ hpres))
    | pairL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.pair .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | pairR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.pair .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        h₁ (ctrlCtx_typing_replace E h₂ hpres))
    | seqL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.seq .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | seqR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.seq .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        h₁ (ctrlCtx_typing_replace E h₂ hpres))
    | letUnitL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.letUnit .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | letUnitR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.letUnit .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        h₁ (ctrlCtx_typing_replace E h₂ hpres))
    | letPairL A₀ B₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letPair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.letPair .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | letSeqL A₀ B₀ C₁ K₁ K₂ =>
      obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, _, rfl,
        hs, hΔ, hΩ, hs₂, hΔ₂, hΩ₂, hM, h₁, h₂⟩ := hasCType_inv_letSeq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
      exact .perm ((hΔ₂.append_left Δ₁).trans hΔ) ((hΩ₂.append_left Ω₁).trans hΩ)
        (HasCType.letSeq .nil (linSplit_append Δ₁ (Δ₂₁ ++ Δ₂₂))
          (linSplit_append Ω₁ (Ω₂₁ ++ Ω₂₂))
          .nil (linSplit_append Δ₂₁ Δ₂₂) (linSplit_append Ω₂₁ Ω₂₂)
          (ctrlCtx_typing_replace E hM hpres) h₁ h₂)
    | await =>
      obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
      exact .await (ctrlCtx_typing_replace E h hpres)
    | assocL =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
      exact .assocL (ctrlCtx_typing_replace E h hpres)
    | assocR =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
      exact .assocR (ctrlCtx_typing_replace E h hpres)
    | interch =>
      obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
      exact .interch (ctrlCtx_typing_replace E h hpres)
    | qifCond M₁ M₀ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, hΩ, hc, h₁, h₀⟩ := hasCType_inv_qif ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ hΩ (.qif .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
        (ctrlCtx_typing_replace E hc hpres) h₁ h₀)
    | sinkArg ζ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, h₁, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ (List.Perm.cons ζ hΩ |>.trans hζ)
        (.sink .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
          (ctrlCtx_typing_replace E h₁ hpres) h₂)
    | sinkBody ζ q =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, h₁, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      exact .perm hΔ (List.Perm.cons ζ hΩ |>.trans hζ)
        (.sink .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
          h₁ (ctrlCtx_typing_replace E h₂ hpres))
  | _, .qifThen q E M₀, _, _, _, _, _, ht, hpres => by
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, hΩ, hc, h₁, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ hΩ (.qif .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
      hc (ctrlCtx_typing_replace E h₁ hpres) h₀)
  | _, .qifElse q M₁ E, _, _, _, _, _, ht, hpres => by
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, hΩ, hc, h₁, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ hΩ (.qif .nil (linSplit_append Δ₁ Δ₂) (linSplit_append Ω₁ Ω₂)
      hc h₁ (ctrlCtx_typing_replace E h₀ hpres))

theorem perm_pull_mid {α : Type} (a b c : List α) :
    List.Perm (b ++ (a ++ c)) (a ++ (b ++ c)) := by
  simpa only [List.append_assoc] using
    List.Perm.append_right c (List.perm_append_comm (l₁ := b) (l₂ := a))

theorem perm_interch {α : Type} (a b c d : List α) :
    List.Perm ((a ++ b) ++ (c ++ d)) ((a ++ c) ++ (b ++ d)) := by
  have hbc : List.Perm (b ++ (c ++ d)) (c ++ (b ++ d)) := perm_pull_mid b c d |>.symm
  have h1 : List.Perm (a ++ (b ++ (c ++ d))) (a ++ (c ++ (b ++ d))) := List.Perm.append_left a hbc
  simpa only [List.append_assoc] using h1

theorem perm_swap_mid {α : Type} (a b c d : List α) :
    List.Perm ((a ++ b) ++ (c ++ d)) ((b ++ d) ++ (a ++ c)) :=
  (perm_interch a b c d).trans List.perm_append_comm

theorem perm_letSeqQif {α : Type} (a b c d : List α) :
    List.Perm ((a ++ (c ++ b)) ++ d) ((a ++ b) ++ (c ++ d)) := by
  have h1 : List.Perm (a ++ (c ++ b)) (c ++ (a ++ b)) := (perm_pull_mid a c b).symm
  have h2 : List.Perm ((c ++ (a ++ b)) ++ d) ((a ++ b) ++ (c ++ d)) := by
    have ha := List.Perm.append_right d (List.perm_append_comm (l₁ := c) (l₂ := a ++ b))
    simpa only [List.append_assoc] using ha
  exact (List.Perm.append_right d h1).trans h2

theorem localCtrlStep_preserves_typing {N S : Nat} {c : List (Fin N × Bool)}
    {st st' : CtrlConfig K N S} (hstep : LocalCtrlStep K N S c st st') :
    ∀ {Δ : List (Fin N)} {Ω : List (Fin S)} {B : Ty},
      HasCType N S [] Δ Ω st.term B → HasCType N S [] Δ Ω st'.term B := by
  intro Δ Ω B ht
  cases hstep with
  | beta =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨B', hB', hbody⟩ := hasCType_inv_lam h₁
    cases hB'
    exact .perm hΔ hΩ (hasCType_subst0 hbody h₂)
  | letUnit =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letUnit ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, _, rfl, rfl⟩ := hasCType_inv_unit h₁
    exact .perm hΔ hΩ h₂
  | letPair =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letPair ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₁₁, Ω₁₂, _, _, heq, hs₁, hΔ₁, hΩ₁, hv₁, hv₂⟩ :=
      hasCType_inv_pair h₁
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using
        ((List.Perm.append_left Δ₂ hΔ₁).trans List.perm_append_comm).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.append_left Ω₂ hΩ₁).trans List.perm_append_comm).trans hΩ)
      (hasCType_substPair h₂ hv₁ hv₂)
  | letSeq =>
    obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, _, rfl,
      hs, hΔ, hΩ, hs₂, hΔ₂, hΩ₂, hM, h₁, h₂⟩ := hasCType_inv_letSeq ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₁₁, Ω₁₂, _, _, heq, hs₁, hΔ₁, hΩ₁, hv₁, hv₂⟩ :=
      hasCType_inv_seq hM
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      ((perm_swap_mid Δ₂₁ Δ₁₁ Δ₂₂ Δ₁₂).trans ((hΔ₁.append hΔ₂).trans hΔ))
      ((perm_swap_mid Ω₂₁ Ω₁₁ Ω₂₂ Ω₁₂).trans ((hΩ₁.append hΩ₂).trans hΩ))
      (.seq .nil (linSplit_append _ _) (linSplit_append _ _)
        (hasCType_subst0 h₁ hv₁) (hasCType_subst0 h₂ hv₂))
  | awaitSeq =>
    obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, heq, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_seq h
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ hΩ (.pair .nil (linSplit_append _ _) (linSplit_append _ _) h₁ h₂)
  | assocL =>
    obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
    obtain ⟨Γ₁₂, Γ₃, Δ₁₂, Δ₃, Ω₁₂, Ω₃, _, _, heq, hs, hΔ, hΩ, h₁₂, h₃⟩ := hasCType_inv_seq h
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, heq₂, hs₂, hΔ₂, hΩ₂, h₁, h₂⟩ := hasCType_inv_seq h₁₂
    cases heq₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₂.append_right Δ₃).trans hΔ)
      (by simpa only [List.append_assoc] using (hΩ₂.append_right Ω₃).trans hΩ)
      (.seq .nil (linSplit_append _ _) (linSplit_append _ _) h₁
        (.seq .nil (linSplit_append _ _) (linSplit_append _ _) h₂ h₃))
  | assocR =>
    obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
    obtain ⟨Γ₁, Γ₂₃, Δ₁, Δ₂₃, Ω₁, Ω₂₃, _, _, heq, hs, hΔ, hΩ, h₁, h₂₃⟩ := hasCType_inv_seq h
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₂, Γ₃, Δ₂, Δ₃, Ω₂, Ω₃, _, _, heq₂, hs₂, hΔ₂, hΩ₂, h₂, h₃⟩ := hasCType_inv_seq h₂₃
    cases heq₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      (by simpa only [← List.append_assoc] using (hΔ₂.append_left Δ₁).trans hΔ)
      (by simpa only [← List.append_assoc] using (hΩ₂.append_left Ω₁).trans hΩ)
      (.seq .nil (linSplit_append _ _) (linSplit_append _ _)
        (.seq .nil (linSplit_append _ _) (linSplit_append _ _) h₁ h₂) h₃)
  | interch =>
    obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, heq, hs, hΔ, hΩ, hp₁, hp₂⟩ := hasCType_inv_pair h
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₁₁, Ω₁₂, _, _, heq₁, hs₁, hΔ₁, hΩ₁, h₁, h₂⟩ :=
      hasCType_inv_seq hp₁
    cases heq₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₂₁, Ω₂₂, _, _, heq₂, hs₂, hΔ₂, hΩ₂, h₃, h₄⟩ :=
      hasCType_inv_seq hp₂
    cases heq₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      ((perm_interch Δ₁₁ Δ₁₂ Δ₂₁ Δ₂₂).symm.trans ((hΔ₁.append hΔ₂).trans hΔ))
      ((perm_interch Ω₁₁ Ω₁₂ Ω₂₁ Ω₂₂).symm.trans ((hΩ₁.append hΩ₂).trans hΩ))
      (.seq .nil (linSplit_append _ _) (linSplit_append _ _)
        (.pair .nil (linSplit_append _ _) (linSplit_append _ _) h₁ h₃)
        (.pair .nil (linSplit_append _ _) (linSplit_append _ _) h₂ h₄))
  | letSeqQif =>
    obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, C₂, rfl,
      hs, hΔ, hΩ, hs₂, hΔ₂, hΩ₂, hM, hK₁, hK₂⟩ := hasCType_inv_letSeq ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    obtain ⟨Γq, Γm, Δq, Δm, Ωq, Ωm, A_qif, heq, hsq, hΔq, hΩq, hwq, hm₁, hm₀⟩ :=
      hasCType_inv_qif hM
    cases heq
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hsq
    have hs₁ := hasCType_subst0 hK₁ hm₁
    have hs₀ := hasCType_subst0 hK₁ hm₀
    have hqif' : HasCType N S [] (Δq ++ (Δ₂₁ ++ Δm)) (Ωq ++ (Ω₂₁ ++ Ωm))
        (.qif (.wire _) (_ ) (_)) (.seq _ Q) :=
      .qif .nil (linSplit_append _ _) (linSplit_append _ _) hwq hs₁ hs₀
    exact .perm
      ((perm_letSeqQif Δq Δm Δ₂₁ Δ₂₂).trans ((hΔq.append hΔ₂).trans hΔ))
      ((perm_letSeqQif Ωq Ωm Ω₂₁ Ω₂₂).trans ((hΩq.append hΩ₂).trans hΩ))
      (.letSeq .nil (linSplit_append _ _) (linSplit_append _ _)
        .nil (linSplit_append [] Δ₂₂) (linSplit_append [] Ω₂₂)
        hqif' (.var (by simp [singleVarCtx, AllNone])) hK₂)
  | sinkPairL =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_pair ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.pair .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
  | sinkPairR =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_pair ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₀, Ω₂₁, Ω₂₂, hs₂, hΔ₂, hΩ₂, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      ((perm_pull_mid Δ₁ Δ₂₁ Δ₂₂).trans ((hΔ₂.append_left Δ₁).trans hΔ))
      (((List.Perm.cons _ (perm_pull_mid Ω₁ Ω₂₁ Ω₂₂)).trans List.perm_middle.symm).trans
        ((List.Perm.append_left Ω₁ (List.Perm.cons _ hΩ₂ |>.trans hζ)).trans hΩ))
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.pair .nil (linSplit_append _ _) (linSplit_append _ _) h₁ hm))
  | sinkSeqL =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_seq ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.seq .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
  | sinkSeqR =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_seq ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₀, Ω₂₁, Ω₂₂, hs₂, hΔ₂, hΩ₂, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      ((perm_pull_mid Δ₁ Δ₂₁ Δ₂₂).trans ((hΔ₂.append_left Δ₁).trans hΔ))
      (((List.Perm.cons _ (perm_pull_mid Ω₁ Ω₂₁ Ω₂₂)).trans List.perm_middle.symm).trans
        ((List.Perm.append_left Ω₁ (List.Perm.cons _ hΩ₂ |>.trans hζ)).trans hΩ))
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.seq .nil (linSplit_append _ _) (linSplit_append _ _) h₁ hm))
  | sinkAppL =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.app .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
  | sinkAppR =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₀, Ω₂₁, Ω₂₂, hs₂, hΔ₂, hΩ₂, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      ((perm_pull_mid Δ₁ Δ₂₁ Δ₂₂).trans ((hΔ₂.append_left Δ₁).trans hΔ))
      (((List.Perm.cons _ (perm_pull_mid Ω₁ Ω₂₁ Ω₂₂)).trans List.perm_middle.symm).trans
        ((List.Perm.append_left Ω₁ (List.Perm.cons _ hΩ₂ |>.trans hζ)).trans hΩ))
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.app .nil (linSplit_append _ _) (linSplit_append _ _) h₁ hm))
  | sinkLetUnitL =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letUnit ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.letUnit .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
  | sinkLetUnitR =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letUnit ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₀, Ω₂₁, Ω₂₂, hs₂, hΔ₂, hΩ₂, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₂
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    exact .perm
      ((perm_pull_mid Δ₁ Δ₂₁ Δ₂₂).trans ((hΔ₂.append_left Δ₁).trans hΔ))
      (((List.Perm.cons _ (perm_pull_mid Ω₁ Ω₂₁ Ω₂₂)).trans List.perm_middle.symm).trans
        ((List.Perm.append_left Ω₁ (List.Perm.cons _ hΩ₂ |>.trans hζ)).trans hΩ))
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.letUnit .nil (linSplit_append _ _) (linSplit_append _ _) h₁ hm))
  | sinkLetPair =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_letPair ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.letPair .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
  | sinkLetSeq =>
    obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, Ω₂₁, Ω₂₂, _, rfl,
      hs, hΔ, hΩ, hs₂, hΔ₂, hΩ₂, hM, h₁, h₂⟩ := hasCType_inv_letSeq ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hm⟩ :=
      hasCType_inv_sink hM
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using ((hΔ₁.append hΔ₂).trans hΔ))
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append hΩ₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append Δ₁₁ (Δ₁₂ ++ (Δ₂₁ ++ Δ₂₂)))
        (linSplit_append Ω₁₁ (Ω₁₂ ++ (Ω₂₁ ++ Ω₂₂))) hw
        (.letSeq .nil (linSplit_append Δ₁₂ (Δ₂₁ ++ Δ₂₂))
          (linSplit_append Ω₁₂ (Ω₂₁ ++ Ω₂₂))
          .nil (linSplit_append Δ₂₁ Δ₂₂) (linSplit_append Ω₂₁ Ω₂₂) hm h₁ h₂))
  | sinkAwait =>
    obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, hw, hm⟩ := hasCType_inv_sink h
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ (List.Perm.cons _ hΩ |>.trans hζ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw (.await hm))
  | sinkAssocL =>
    obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, hw, hm⟩ := hasCType_inv_sink h
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ (List.Perm.cons _ hΩ |>.trans hζ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw (.assocL hm))
  | sinkAssocR =>
    obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, hw, hm⟩ := hasCType_inv_sink h
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ (List.Perm.cons _ hΩ |>.trans hζ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw (.assocR hm))
  | sinkInterch =>
    obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, hw, hm⟩ := hasCType_inv_sink h
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    exact .perm hΔ (List.Perm.cons _ hΩ |>.trans hζ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw (.interch hm))
  | sinkQifCond =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, hΩ, hc, h₁, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀, Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ, hw, hcm⟩ :=
      hasCType_inv_sink hc
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    exact .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      (by simpa only [List.append_assoc] using
        ((List.Perm.cons _ (hΩ₁.append_right Ω₂)).trans (hζ.append_right Ω₂)).trans hΩ)
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.qif .nil (linSplit_append _ _) (linSplit_append _ _) hcm h₁ h₀))
  | sinkSink =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ, h₁, h₂⟩ := hasCType_inv_sink ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Γ₁₁, Γ₁₂, Δ₁₁, Δ₁₂, Ω₀', Ω₁₁, Ω₁₂, hs₁, hΔ₁, hΩ₁, hζ₁, hw, hm⟩ :=
      hasCType_inv_sink h₁
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
    refine .perm
      (by simpa only [List.append_assoc] using (hΔ₁.append_right Δ₂).trans hΔ)
      ?_
      (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hw
        (.sink .nil (linSplit_append _ _) (linSplit_append _ _) hm h₂))
    refine (List.Perm.cons _ List.perm_middle).trans ?_
    refine ((List.Perm.swap _ _ _).trans (List.Perm.cons _ ?_)).trans hζ
    have hpA : List.Perm (Ω₁₁ ++ (Ω₁₂ ++ Ω₂)) (Ω₀' ++ Ω₂) := by
      simpa only [List.append_assoc] using List.Perm.append_right Ω₂ hΩ₁
    refine ((List.Perm.cons _ hpA).trans ?_).trans hΩ
    simpa only [List.cons_append] using List.Perm.append_right Ω₂ hζ₁
  | sinkSwap _ =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₀, Ω₁, Ω₂, hs, hΔ, hΩ, hζ₁, hw₁, hrest⟩ := hasCType_inv_sink ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, _, _, rfl⟩ := hasCType_inv_wire hw₁
    obtain ⟨Γ₂₁, Γ₂₂, Δ₂₁, Δ₂₂, Ω₀', Ω₂₁, Ω₂₂, hs₂, hΔ₂, hΩ₂, hζ₂, hw₂, hm⟩ :=
      hasCType_inv_sink hrest
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
    obtain ⟨_, _, _, rfl⟩ := hasCType_inv_wire hw₂
    simp only [List.nil_append] at hΩ hΩ₂
    exact .perm
      ((perm_pull_mid Δ₁ Δ₂₁ Δ₂₂).trans ((hΔ₂.append_left Δ₁).trans hΔ))
      ((List.Perm.swap _ _ _).trans
        (List.Perm.cons _ ((List.Perm.cons _ hΩ₂ |>.trans hζ₂).trans hΩ) |>.trans hζ₁))
      (.sink .nil (linSplit_append Δ₂₁ (Δ₁ ++ Δ₂₂)) (linSplit_append [] _) hw₂
        (.sink .nil (linSplit_append Δ₁ Δ₂₂) (linSplit_append [] _) hw₁ hm))
  | ctrlGate hw hlen _ _ =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, hΩ, h₁, h₂⟩ := hasCType_inv_app ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, harr, rfl, rfl⟩ := hasCType_inv_gate h₁
    cases harr
    simp only [List.nil_append] at hΔ hΩ
    exact .perm hΔ hΩ h₂
  | ctrlPermMerge hready =>
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A_qif, rfl, hs, hΔ, hΩ, hw, _, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, _, hq, rfl⟩ := hasCType_inv_wire hw
    simp only [List.nil_append] at hΩ
    simp only [readyQifMerge?] at hready
    split at hready
    · split at hready
      · rename_i b₁ b₀ hb₁ hb₀
        split at hready
        · cases hready
          exact .perm ((List.perm_append_comm.trans (hq.append_right Δ₂)).trans hΔ) hΩ
            (hasCType_stripSinks_ground_seq _ h₀ hb₀).2
        · cases hready
      · cases hready
    · cases hready

theorem ctrlStep_preserves_typing {N S : Nat}
    {st st' : CtrlConfig K N S} (hstep : CtrlStep K N S st st')
    {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty}
    (ht : HasCType N S [] Δ Ω st.term A) :
    HasCType N S [] Δ Ω st'.term A := by
  cases hstep with
  | ctxStep E hloc =>
    exact ctrlCtx_typing_replace E ht (localCtrlStep_preserves_typing hloc)

end TypingPreservation

/-! ## Step and multi-step soundness (`ctrlStep_sound`, `ctrlStar_sound`) -/

section ConfigSoundness
variable {K : Type} [Scalar K] [GateInterp K]

omit [GateInterp K] in
theorem bsum_ite_eq_const {xs : Ports} (x : Basis xs) (v : K) :
    bsum xs (fun y => if y = x then v else 0) = v := by
  rw [bsum_congr (f := fun y => if y = x then v else 0) (g := fun y => if x = y then v else 0)
    (fun _ => by simp only [eq_comm])]
  exact bsum_ite_eq' xs x (fun _ => v)

omit [GateInterp K] in
theorem asum_ite_eq (T : Ty) (a : Asn T) (f : Asn T → K) :
    asum T (fun b => (if a = b then 1 else 0) * f b) = f a := by
  unfold asum
  have h1 : ∀ b₁ : Basis (T.ports true),
      bsum (T.ports false) (fun b₂ => (if a = (b₁, b₂) then (1 : K) else 0) * f (b₁, b₂)) =
      if a.1 = b₁ then f a else 0 := by
    intro b₁
    by_cases hfst : a.1 = b₁
    · have h2 : ∀ b₂ : Basis (T.ports false),
          (if a = (b₁, b₂) then (1 : K) else 0) * f (b₁, b₂) =
          if a.2 = b₂ then f a else 0 := by
        intro b₂
        by_cases hsnd : a.2 = b₂
        · have heq : a = (b₁, b₂) := Prod.ext hfst hsnd
          simp [heq]
        · have hne : a ≠ (b₁, b₂) := fun h => hsnd (congrArg Prod.snd h)
          simp [hne, hsnd]
      rw [bsum_congr h2, bsum_ite_eq']
      simp [hfst]
    · have h2 : ∀ b₂ : Basis (T.ports false),
          (if a = (b₁, b₂) then (1 : K) else 0) * f (b₁, b₂) = 0 := by
        intro b₂
        have hne : a ≠ (b₁, b₂) := fun h => hfst (congrArg Prod.fst h)
        simp [hne]
      rw [bsum_congr h2, bsum_zero]
      simp [hfst]
  rw [bsum_congr h1, bsum_ite_eq']

omit [GateInterp K] in
theorem asum_bsum_comm {T : Ty} {xs : Ports} (f : Asn T → Basis xs → K) :
    asum T (fun α => bsum xs (fun y => f α y)) =
      bsum xs (fun y => asum T (fun α => f α y)) := by
  unfold asum
  have h1 : ∀ b₁ : Basis (T.ports true),
      bsum (T.ports false) (fun b₂ => bsum xs fun y => f (b₁, b₂) y) =
      bsum xs (fun y => bsum (T.ports false) fun b₂ => f (b₁, b₂) y) :=
    fun b₁ => bsum_comm _ _ _
  rw [bsum_congr h1, bsum_comm]

theorem basis_eq_of_flat_eq {xs : Ports} {a b : Basis xs}
    (h : Basis.flat a = Basis.flat b) : a = b :=
  Basis.toFin_injective (Fin.ext h)

theorem semTerm_cWireTuple {N S : Nat} :
    ∀ (ws : List (Fin N)) (x : Basis (qs N)) (s : Basis (qs S))
      (β : Asn (qTupleTy ws.length)),
    (semTerm (cWireTuple (S := S) ws) (qTupleTy ws.length) [] x s β : K) =
      if Basis.flat β.1 = Basis.flat (gatherWires ws x) then 1 else 0
  | [], _, _, β => by
    have h0 : Basis.flat β.1 = 0 := by
      simpa [Basis.flat] using Nat.lt_one_iff.mp (Basis.flat_lt β.1)
    change (1 : K) = if Basis.flat β.1 = 0 then 1 else 0
    simp [h0]
  | [q], x, s, β => by
    have hfb : Basis.flat β.1 = β.1.1.val := by
      rcases β.1 with ⟨v, ⟨⟩⟩
      show ((qs 0).prod * v.val + 0) = v.val
      simp [qs]
    have hgw : Basis.flat (gatherWires [q] x) = (qRead q.val x).val := by
      simp [gatherWires, Basis.flat]
    change (if β.1.1 = qRead q.val x then (1 : K) else 0) =
      if Basis.flat β.1 = Basis.flat (gatherWires [q] x) then 1 else 0
    rw [hfb, hgw]
    by_cases h : β.1.1 = qRead q.val x
    · simp [h]
    · have hv : β.1.1.val ≠ (qRead q.val x).val := fun e => h (Fin.ext e)
      simp [h, hv]
  | q :: q' :: rest, x, s, β => by
    let β2 : Asn (qTupleTy (rest.length + 1)) := ((split β.1).2, (split β.2).2)
    have ih := semTerm_cWireTuple (q' :: rest) x s β2
    simp only [cWireTuple, qTupleTy, List.length_cons, semTerm] at ih ⊢
    rw [ih]
    have hsplit : Basis.flat β.1 =
        (split β.1).1.1.val * 2 ^ (rest.length + 1) + Basis.flat (split β.1).2 := by
      have happ : append (split (xs := Ty.ports true Q) (ys := Ty.ports true (qTupleTy (rest.length + 1))) β.1).1
                         (split (xs := Ty.ports true Q) (ys := Ty.ports true (qTupleTy (rest.length + 1))) β.1).2 = β.1 :=
        Basis.append_split _
      have hfl : Basis.flat β.1 =
          Basis.flat (split (xs := Ty.ports true Q) (ys := Ty.ports true (qTupleTy (rest.length + 1))) β.1).1 *
            List.prod (Ty.ports true (qTupleTy (rest.length + 1))) +
          Basis.flat (split (xs := Ty.ports true Q) (ys := Ty.ports true (qTupleTy (rest.length + 1))) β.1).2 :=
        (congrArg Basis.flat happ).symm.trans (Sim.flat_append _ _)
      simp only [qTupleTy_ports_true, qs_prod] at hfl
      have h1 : Basis.flat (split β.1).1 = (split β.1).1.1.val := by
        rcases (split β.1).1 with ⟨v, ⟨⟩⟩
        show ((qs 0).prod * v.val + 0) = v.val
        simp [qs]
      simpa [h1] using hfl
    have hgw : Basis.flat (gatherWires (q :: q' :: rest) x) =
        (qRead q.val x).val * 2 ^ (rest.length + 1) + Basis.flat (gatherWires (q' :: rest) x) := by
      show (qs (rest.length + 1)).prod * (qRead q.val x).val + Basis.flat (gatherWires (q' :: rest) x) = _
      rw [qs_prod, Nat.mul_comm]
    have hlt₁ : Basis.flat (split β.1).2 < 2 ^ (rest.length + 1) := by
      rw [← qs_prod (rest.length + 1), ← qTupleTy_ports_true (rest.length + 1)]
      exact Basis.flat_lt _
    have hlt₂ : Basis.flat (gatherWires (q' :: rest) x) < 2 ^ (rest.length + 1) :=
      flat_qs_lt _
    have hiff : ((split β.1).1.1 = qRead q.val x ∧
          Basis.flat (split β.1).2 = Basis.flat (gatherWires (q' :: rest) x)) ↔
        Basis.flat β.1 = Basis.flat (gatherWires (q :: q' :: rest) x) := by
      rw [hsplit, hgw]
      have hpos : 0 < 2 ^ (rest.length + 1) := Nat.pow_pos (by decide)
      constructor
      · rintro ⟨hq, hr⟩; rw [hq, hr]
      · intro heq
        have hd := congrArg (· / 2 ^ (rest.length + 1)) heq
        have hm := congrArg (· % 2 ^ (rest.length + 1)) heq
        rw [Nat.add_comm _ (Basis.flat (split β.1).2), Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt hlt₁, Nat.zero_add,
          Nat.add_comm _ (Basis.flat (gatherWires (q' :: rest) x)), Nat.add_mul_div_right _ _ hpos,
          Nat.div_eq_of_lt hlt₂, Nat.zero_add] at hd
        rw [Nat.add_comm _ (Basis.flat (split β.1).2), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hlt₁,
          Nat.add_comm _ (Basis.flat (gatherWires (q' :: rest) x)), Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt hlt₂] at hm
        exact ⟨Fin.ext hd, hm⟩
    by_cases hfl : Basis.flat β.1 = Basis.flat (gatherWires (q :: q' :: rest) x)
    · obtain ⟨h1, h2⟩ := hiff.mpr hfl
      simp only [β2, h1, h2, ite_true, K_one_mul]
      exact (ite_eq_left hfl).symm
    · by_cases h1 : (split β.1).1.1 = qRead q.val x <;>
        by_cases h2 : Basis.flat (split β.1).2 = Basis.flat (gatherWires (q' :: rest) x)
      · exact absurd (hiff.mp ⟨h1, h2⟩) hfl
      · simp only [β2, h1, h2, ite_true, ite_false, K_mul_zero]
        exact (ite_eq_right hfl).symm
      · simp only [β2, h1, h2, ite_true, ite_false, K_zero_mul]
        exact (ite_eq_right hfl).symm
      · simp only [β2, h1, h2, ite_false, K_zero_mul]
        exact (ite_eq_right hfl).symm

theorem scatterWires_eq_of_eq_outside {N : Nat} :
    ∀ (ws : List (Fin N)) (v : Basis (qs ws.length)) {y x : Basis (qs N)},
    (∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x) →
    scatterWires ws v y = scatterWires ws v x
  | [], (), _, _, hout =>
    qRead_ext fun r => hout r (fun hm => nomatch hm)
  | q :: ws, (b, v), y, x, hout => by
    simp only [scatterWires]
    apply scatterWires_eq_of_eq_outside ws v
    intro r hr
    by_cases hrq : r = q
    · subst hrq; rw [qRead_qSet_same r.isLt, qRead_qSet_same r.isLt]
    · rw [qRead_qSet_ne (fun h => hrq (Fin.ext h)), qRead_qSet_ne (fun h => hrq (Fin.ext h))]
      exact hout r (fun hm => by rcases List.mem_cons.mp hm with rfl | hm' <;> contradiction)

/-- List of qubit values at wire positions `ws`. -/
def wireBits {N : Nat} : List (Fin N) → Basis (qs N) → List (Fin 2)
  | [], _ => []
  | q :: ws, x => qRead q.val x :: wireBits ws x

theorem wireBits_append {N : Nat} : ∀ (ws₁ ws₂ : List (Fin N)) (x : Basis (qs N)),
    wireBits (ws₁ ++ ws₂) x = wireBits ws₁ x ++ wireBits ws₂ x
  | [], _, _ => rfl
  | _ :: ws₁, ws₂, x => congrArg _ (wireBits_append ws₁ ws₂ x)

theorem wireBits_length {N : Nat} : ∀ (ws : List (Fin N)) (x : Basis (qs N)),
    (wireBits ws x).length = ws.length
  | [], _ => rfl
  | _ :: ws, x => congrArg Nat.succ (wireBits_length ws x)

theorem basis_cast_cons {n₁ n₂ : Nat} (h1 : n₁ + 1 = n₂ + 1) (h2 : n₁ = n₂)
    (a : Fin 2) (u : Basis (qs n₁)) :
    (h1 ▸ ((a, u) : Basis (qs (n₁ + 1))) : Basis (qs (n₂ + 1))) = (a, h2 ▸ u) := by
  subst h2; rfl

theorem gatherWires_cast_iff_wireBits {N : Nat} :
    ∀ (ws₀ ws₁ : List (Fin N)) (hlen : ws₁.length = ws₀.length) (y x : Basis (qs N)),
    gatherWires ws₀ y = hlen ▸ gatherWires ws₁ x ↔ wireBits ws₀ y = wireBits ws₁ x
  | [], [], _, _, _ => by simp [gatherWires, wireBits]
  | q₀ :: ws₀, q₁ :: ws₁, hlen, y, x => by
    have hlen' : ws₁.length = ws₀.length := Nat.succ.inj hlen
    have ih := gatherWires_cast_iff_wireBits ws₀ ws₁ hlen' y x
    simp only [gatherWires, wireBits, List.cons.injEq]
    rw [basis_cast_cons hlen hlen' (qRead q₁.val x) (gatherWires ws₁ x)]
    constructor
    · intro h
      have hf := congrArg Prod.fst h
      have hs := congrArg Prod.snd h
      exact ⟨hf, ih.mp hs⟩
    · intro ⟨hf, hs⟩
      exact Prod.ext hf (ih.mpr hs)

theorem wireBits_permWires {N : Nat} {ws₀ ws₁ : List (Fin N)}
    (hnd : ws₀.Nodup) (hlen : ws₁.length = ws₀.length) (x : Basis (qs N)) :
    wireBits ws₀ (permWires ws₀ ws₁ hlen x) = wireBits ws₁ x := by
  rw [← gatherWires_cast_iff_wireBits ws₀ ws₁ hlen]
  unfold permWires
  exact gatherWires_scatterWires ws₀ hnd _ x

/-- Check whether all sink assignments `(ζ, q) ∈ sk` match between `x` and `s`. -/
def sinkPred {N S : Nat} (sk : List (Fin S × Fin N)) (x : Basis (qs N)) (s : Basis (qs S)) : Bool :=
  sk.all fun (ζ, q) => qRead ζ.val s == qRead q.val x

theorem semTerm_wrapSinks {N S : Nat} :
    ∀ (sk : List (Fin S × Fin N)) (M : CTerm N S) (A : Ty)
      (env : List EnvEntry) (x : Basis (qs N)) (s : Basis (qs S)) (β : Asn A),
    (semTerm (wrapSinks sk M) A env x s β : K) =
      if sinkPred sk x s then semTerm M A env x s β else 0
  | [], M, A, env, x, s, β => by simp [wrapSinks, sinkPred]
  | (ζ, q) :: rest, M, A, env, x, s, β => by
    have ih := semTerm_wrapSinks rest M A env x s β
    simp only [wrapSinks, semTerm, sinkPred, List.all_cons, ih]
    by_cases h1 : qRead ζ.val s = qRead q.val x
    · simp [h1]
    · simp [h1]

theorem sinkPred_eq_of_wireBits {N S : Nat} :
    ∀ (sk₀ sk₁ : List (Fin S × Fin N)) {y x : Basis (qs N)} (s : Basis (qs S)),
    sk₁.map Prod.fst = sk₀.map Prod.fst →
    wireBits (sk₀.map Prod.snd) y = wireBits (sk₁.map Prod.snd) x →
    sinkPred sk₀ y s = sinkPred sk₁ x s
  | [], [], _, _, _, _, _ => rfl
  | (ζ₀, q₀) :: r₀, (ζ₁, q₁) :: r₁, y, x, s, hf, hw => by
    simp only [List.map_cons, List.cons.injEq] at hf
    simp only [List.map_cons, wireBits, List.cons.injEq] at hw
    simp only [sinkPred, List.all_cons]
    have ihr := sinkPred_eq_of_wireBits r₀ r₁ s hf.2 hw.2
    rw [hf.1, hw.1]
    exact congrArg (_ && ·) ihr

theorem sameGroundShape_cGroundWires_length {N S : Nat} :
    ∀ {V₁ V₀ : CTerm N S} {b₁ b₀ : List (Fin N)},
    sameGroundShape V₁ V₀ = true →
    cGroundWires? V₁ = some b₁ →
    cGroundWires? V₀ = some b₀ →
    b₁.length = b₀.length
  | .wire _, .wire _, b₁, b₀, _, h₁, h₀ => by
    simp only [cGroundWires?] at h₁ h₀; cases h₁; cases h₀; rfl
  | .unit, .unit, b₁, b₀, _, h₁, h₀ => by
    simp only [cGroundWires?] at h₁ h₀; cases h₁; cases h₀; rfl
  | .pair U₁ U₂, .pair W₁ W₂, b₁, b₀, hsh, h₁, h₀ => by
    simp only [sameGroundShape, Bool.and_eq_true] at hsh
    simp only [cGroundWires?] at h₁ h₀
    cases h11 : cGroundWires? U₁ <;> cases h12 : cGroundWires? U₂ <;>
      cases h01 : cGroundWires? W₁ <;> cases h02 : cGroundWires? W₂ <;>
      simp [h11, h12, h01, h02] at h₁ h₀
    cases h₁; cases h₀
    simp only [List.length_append]
    rw [sameGroundShape_cGroundWires_length hsh.1 h11 h01,
      sameGroundShape_cGroundWires_length hsh.2 h12 h02]
  | .seq U₁ U₂, .seq W₁ W₂, b₁, b₀, hsh, h₁, h₀ => by
    simp only [sameGroundShape, Bool.and_eq_true] at hsh
    simp only [cGroundWires?] at h₁ h₀
    cases h11 : cGroundWires? U₁ <;> cases h12 : cGroundWires? U₂ <;>
      cases h01 : cGroundWires? W₁ <;> cases h02 : cGroundWires? W₂ <;>
      simp [h11, h12, h01, h02] at h₁ h₀
    cases h₁; cases h₀
    simp only [List.length_append]
    rw [sameGroundShape_cGroundWires_length hsh.1 h11 h01,
      sameGroundShape_cGroundWires_length hsh.2 h12 h02]
  | .wire _, .unit, _, _, hsh, _, _ | .wire _, .pair .., _, _, hsh, _, _
  | .wire _, .seq .., _, _, hsh, _, _ | .unit, .wire _, _, _, hsh, _, _
  | .unit, .pair .., _, _, hsh, _, _ | .unit, .seq .., _, _, hsh, _, _
  | .pair .., .wire _, _, _, hsh, _, _ | .pair .., .unit, _, _, hsh, _, _
  | .pair .., .seq .., _, _, hsh, _, _ | .seq .., .wire _, _, _, hsh, _, _
  | .seq .., .unit, _, _, hsh, _, _ | .seq .., .pair .., _, _, hsh, _, _ => by
    simp [sameGroundShape] at hsh
  | .var _, V₀, _, _, hsh, _, _ | .lam .., V₀, _, _, hsh, _, _
  | .app .., V₀, _, _, hsh, _, _ | .letUnit .., V₀, _, _, hsh, _, _
  | .letPair .., V₀, _, _, hsh, _, _ | .letSeq .., V₀, _, _, hsh, _, _
  | .await _, V₀, _, _, hsh, _, _ | .assocL _, V₀, _, _, hsh, _, _
  | .assocR _, V₀, _, _, hsh, _, _ | .interch _, V₀, _, _, hsh, _, _
  | .qif .., V₀, _, _, hsh, _, _ | .sink .., V₀, _, _, hsh, _, _
  | .gate .., V₀, _, _, hsh, _, _ => by
    cases V₀ <;> simp [sameGroundShape] at hsh

theorem semTerm_sameGroundShape_eq {N S : Nat} :
    ∀ {V₁ V₀ : CTerm N S} {b₁ b₀ : List (Fin N)},
    sameGroundShape V₁ V₀ = true →
    cGroundWires? V₁ = some b₁ →
    cGroundWires? V₀ = some b₀ →
    ∀ {y x : Basis (qs N)},
    wireBits b₀ y = wireBits b₁ x →
    ∀ (A : Ty) (s : Basis (qs S)) (γ : Asn A),
    (semTerm V₀ A [] y s γ : K) = semTerm V₁ A [] x s γ
  | .wire q₁, .wire q₀, b₁, b₀, _, h₁, h₀, y, x, hw, A, s, γ => by
    simp only [cGroundWires?] at h₁ h₀; cases h₁; cases h₀
    simp only [wireBits, List.cons.injEq] at hw
    cases A with
    | qreg n =>
      cases n with
      | zero => rfl
      | succ k => cases k with | zero => simp [semTerm, hw.1] | succ _ => rfl
    | _ => rfl
  | .unit, .unit, _, _, _, _, _, _, _, _, A, _, _ => by
    cases A <;> rfl
  | .pair U₁ U₂, .pair W₁ W₂, b₁, b₀, hsh, h₁, h₀, y, x, hw, A, s, γ => by
    simp only [sameGroundShape, Bool.and_eq_true] at hsh
    simp only [cGroundWires?] at h₁ h₀
    cases h11 : cGroundWires? U₁ <;> cases h12 : cGroundWires? U₂ <;>
      cases h01 : cGroundWires? W₁ <;> cases h02 : cGroundWires? W₂ <;>
      simp [h11, h12, h01, h02] at h₁ h₀
    cases h₁; cases h₀
    rename_i b11 b12 b01 b02
    have hlen1 : b11.length = b01.length := sameGroundShape_cGroundWires_length hsh.1 h11 h01
    rw [wireBits_append, wireBits_append] at hw
    have hwb := List.append_inj hw (by simp [wireBits_length, hlen1])
    cases A <;> simp only [semTerm]
    rw [semTerm_sameGroundShape_eq hsh.1 h11 h01 hwb.1 _ s _,
      semTerm_sameGroundShape_eq hsh.2 h12 h02 hwb.2 _ s _]
  | .seq U₁ U₂, .seq W₁ W₂, b₁, b₀, hsh, h₁, h₀, y, x, hw, A, s, γ => by
    simp only [sameGroundShape, Bool.and_eq_true] at hsh
    simp only [cGroundWires?] at h₁ h₀
    cases h11 : cGroundWires? U₁ <;> cases h12 : cGroundWires? U₂ <;>
      cases h01 : cGroundWires? W₁ <;> cases h02 : cGroundWires? W₂ <;>
      simp [h11, h12, h01, h02] at h₁ h₀
    cases h₁; cases h₀
    rename_i b11 b12 b01 b02
    have hlen1 : b11.length = b01.length := sameGroundShape_cGroundWires_length hsh.1 h11 h01
    rw [wireBits_append, wireBits_append] at hw
    have hwb := List.append_inj hw (by simp [wireBits_length, hlen1])
    cases A <;> simp only [semTerm]
    rw [semTerm_sameGroundShape_eq hsh.1 h11 h01 hwb.1 _ s _,
      semTerm_sameGroundShape_eq hsh.2 h12 h02 hwb.2 _ s _]
  | .wire _, .unit, _, _, hsh, _, _, _, _, _, _, _, _
  | .wire _, .pair .., _, _, hsh, _, _, _, _, _, _, _, _
  | .wire _, .seq .., _, _, hsh, _, _, _, _, _, _, _, _
  | .unit, .wire _, _, _, hsh, _, _, _, _, _, _, _, _
  | .unit, .pair .., _, _, hsh, _, _, _, _, _, _, _, _
  | .unit, .seq .., _, _, hsh, _, _, _, _, _, _, _, _
  | .pair .., .wire _, _, _, hsh, _, _, _, _, _, _, _, _
  | .pair .., .unit, _, _, hsh, _, _, _, _, _, _, _, _
  | .pair .., .seq .., _, _, hsh, _, _, _, _, _, _, _, _
  | .seq .., .wire _, _, _, hsh, _, _, _, _, _, _, _, _
  | .seq .., .unit, _, _, hsh, _, _, _, _, _, _, _, _
  | .seq .., .pair .., _, _, hsh, _, _, _, _, _, _, _, _ => by
    simp [sameGroundShape] at hsh
  | .var _, V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .lam .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .app .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .letUnit .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .letPair .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .letSeq .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .await _, V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .assocL _, V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .assocR _, V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .interch _, V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .qif .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .sink .., V₀, _, _, hsh, _, _, _, _, _, _, _, _
  | .gate .., V₀, _, _, hsh, _, _, _, _, _, _, _, _ => by
    cases V₀ <;> simp [sameGroundShape] at hsh

theorem ctrlCtx_hole_mem {N S : Nat} :
    ∀ {c : List (Fin N × Bool)} (E : CtrlCtx N S c) {Δ Ω R A},
    HasCType N S [] Δ Ω (E.plug R) A →
    ∃ Δ_R Ω_R B, HasCType N S [] Δ_R Ω_R R B ∧ (∀ r, r ∈ Δ_R → r ∈ Δ)
  | _, .hole, _, _, _, _, ht => ⟨_, _, _, ht, fun _ hr => hr⟩
  | _, .ctx1 f E, _, _, R, _, ht => by
    cases f with
    | appL A₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, _⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | appR A₀ M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, _, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₂
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
    | pairL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, _⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | pairR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, _, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₂
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
    | seqL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, _⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | seqR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, _, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₂
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
    | letUnitL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, _⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | letUnitR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, _, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₂
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
    | letPairL A₀ B₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, _⟩ := hasCType_inv_letPair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | letSeqL A₀ B₀ C₁ K₁ K₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, Δ₁, Δ₂, _, _, _, _, _, _, _, rfl,
        hs, hΔ, _, _, _, _, hM, _, _⟩ := hasCType_inv_letSeq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E hM
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | await =>
      obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
      exact ctrlCtx_hole_mem E h
    | assocL =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
      exact ctrlCtx_hole_mem E h
    | assocR =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
      exact ctrlCtx_hole_mem E h
    | interch =>
      obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
      exact ctrlCtx_hole_mem E h
    | qifCond M₁ M₀ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, _, hc, _, _⟩ := hasCType_inv_qif ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E hc
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | sinkArg ζ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, _, _, _, hs, hΔ, _, _, h₁, _⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_left _ (hm r hr))⟩
    | sinkBody ζ q =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, _, _, _, hs, hΔ, _, _, _, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₂
      exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
  | _, .qifThen q E M₀, _, _, _, _, ht => by
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, _, _, h₁, _⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₁
    exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩
  | _, .qifElse q M₁ E, _, _, _, _, ht => by
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, rfl, hs, hΔ, _, _, _, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨Δ_R, Ω_R, B, hR, hm⟩ := ctrlCtx_hole_mem E h₀
    exact ⟨Δ_R, Ω_R, B, hR, fun r hr => hΔ.mem_iff.mp (List.mem_append_right _ (hm r hr))⟩

theorem ctrlCtx_sound_pure {N S : Nat} :
    ∀ {c : List (Fin N × Bool)} (E : CtrlCtx N S c)
      {Δ : List (Fin N)} {Ω : List (Fin S)} {R R' : CTerm N S} {A : Ty},
    HasCType N S [] Δ Ω (E.plug R) A →
    (∀ {Δ_R Ω_R B}, HasCType N S [] Δ_R Ω_R R B →
      ∀ x s (γ : Asn B), (semTerm R B [] x s γ : K) = semTerm R' B [] x s γ) →
    ∀ x s (β : Asn A), (semTerm (E.plug R) A [] x s β : K) = semTerm (E.plug R') A [] x s β
  | _, .hole, _, _, _, _, _, ht, hp, x, s, β => hp ht x s β
  | _, .ctx1 f E, _, _, R, R', A, ht, hp, x, s, β => by
    cases f with
    | appL A₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, _⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      apply asum_congr; intro α
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | appR A₀ M₁ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, _, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      apply asum_congr; intro α
      rw [ctrlCtx_sound_pure E h₂ hp x s _]
    | pairL M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, _, rfl, hs, _, _, h₁, _⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | pairR M₁ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, _, rfl, hs, _, _, _, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₂ hp x s _]
    | seqL M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, _, rfl, hs, _, _, h₁, _⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | seqR M₁ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, _, rfl, hs, _, _, _, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₂ hp x s _]
    | letUnitL M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, _⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | letUnitR M₁ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, _, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₂ hp x s _]
    | letPairL A₀ B₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, _⟩ := hasCType_inv_letPair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      apply asum_congr; intro α
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | letSeqL A₀ B₀ C₁ K₁ K₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, _, _, _, _, _, _, rfl,
        hs, _, _, _, _, _, hM, _, _⟩ := hasCType_inv_letSeq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      apply asum_congr; intro α
      rw [ctrlCtx_sound_pure E hM hp x s _]
    | await =>
      obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ctrlCtx_sound_pure E h hp x s _
    | assocL =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ctrlCtx_sound_pure E h hp x s _
    | assocR =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ctrlCtx_sound_pure E h hp x s _
    | interch =>
      obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ctrlCtx_sound_pure E h hp x s _
    | qifCond M₁ M₀ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, rfl, hs, _, _, hc, _, _⟩ := hasCType_inv_qif ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E hc hp x s _]
    | sinkArg ζ M₂ =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, hs, _, _, _, h₁, _⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₁ hp x s _]
    | sinkBody ζ q =>
      obtain ⟨Γ₁, Γ₂, _, _, _, _, _, hs, _, _, _, _, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ctrlCtx_sound_pure E h₂ hp x s _]
  | _, .qifThen q E M₀, _, _, _, _, _, ht, hp, x, s, β => by
    obtain ⟨Γ₁, Γ₂, _, _, _, _, _, rfl, hs, _, _, _, h₁, _⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    simp only [CtrlCtx.plug, semTerm]
    congr 1
    split
    · rfl
    · exact ctrlCtx_sound_pure E h₁ hp x s _
  | _, .qifElse q M₁ E, _, _, _, _, _, ht, hp, x, s, β => by
    obtain ⟨Γ₁, Γ₂, _, _, _, _, _, rfl, hs, _, _, _, _, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    simp only [CtrlCtx.plug, semTerm]
    congr 1
    split
    · exact ctrlCtx_sound_pure E h₀ hp x s _
    · rfl

theorem ctrlSatisfied_eq_false_of_mem {N : Nat} {c : List (Fin N × Bool)}
    {q : Fin N} {b : Bool} {x : Basis (qs N)}
    (hmem : (q, b) ∈ c) (hf : ((qRead q.val x).val == if b then 1 else 0) = false) :
    ctrlSatisfied N c x = false := by
  induction c with
  | nil => simp at hmem
  | cons qb rest ih =>
    rcases qb with ⟨q', b'⟩
    simp only [ctrlSatisfied]
    rcases List.mem_cons.mp hmem with heq | hr
    · cases heq; simp [hf]
    · simp [ih hr]

theorem nodup_disjoint_append {α : Type} {l Δ₁ Δ₂ : List α}
    (hp : List.Perm (Δ₁ ++ Δ₂) l) (hnd : l.Nodup) :
    Δ₁.Nodup ∧ Δ₂.Nodup ∧ (∀ x ∈ Δ₁, x ∉ Δ₂) := by
  have hnd' := hp.symm.nodup_iff.mp hnd
  rw [List.nodup_append] at hnd'
  exact ⟨hnd'.1, hnd'.2.1, fun x hx1 hx2 => hnd'.2.2 x hx1 x hx2 rfl⟩

theorem ctrlCtx_sound_op {N S : Nat}
    (c_full c_extra : List (Fin N × Bool)) (M_op : Mat K (qs N) (qs N))
    (R R' : CTerm N S)
    (hloc_R : ∀ {Δ_R Ω_R B}, HasCType N S [] Δ_R Ω_R R B →
      ∀ y x, M_op y x ≠ 0 → ∀ r : Fin N, r ∉ Δ_R → qRead r.val y = qRead r.val x)
    (htrue_R : ∀ {Δ_R Ω_R B}, HasCType N S [] Δ_R Ω_R R B →
      ∀ x s (γ : Asn B), ctrlSatisfied N c_full x = true →
      (semTerm R B [] x s γ : K) = bsum (qs N) fun y => semTerm R' B [] y s γ * M_op y x)
    (hfalse_R : ∀ {Δ_R Ω_R B}, HasCType N S [] Δ_R Ω_R R B →
      ∀ x s (γ : Asn B), ctrlSatisfied N c_extra x = false →
      (semTerm R B [] x s γ : K) = semTerm R' B [] x s γ) :
    ∀ {c : List (Fin N × Bool)} (E : CtrlCtx N S c) (ext : List (Fin N × Bool))
      {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty},
    List.Perm c_full (c_extra ++ c ++ ext) →
    Δ.Nodup →
    HasCType N S [] Δ Ω (E.plug R) A →
    ∀ x s (β : Asn A), ctrlSatisfied N ext x = true →
    (semTerm (E.plug R) A [] x s β : K) =
      bsum (qs N) fun y => semTerm (E.plug R') A [] y s β * (ctrlMat c_full M_op) y x := by
  intro c E
  induction E with
  | hole =>
    intro ext Δ Ω A hperm _ ht x s β hx
    simp only [CtrlCtx.plug] at ht ⊢
    by_cases hce : ctrlSatisfied N c_extra x = true
    · have hcfull : ctrlSatisfied N c_full x = true := by
        rw [ctrlSatisfied_perm hperm, List.append_nil, ctrlSatisfied_append, hce, hx, Bool.and_true]
      rw [htrue_R ht x s β hcfull]
      apply bsum_congr; intro y
      simp only [ctrlMat, hcfull, ite_true]
    · have hcef : ctrlSatisfied N c_extra x = false := Bool.eq_false_iff.mpr hce
      have hcfull : ctrlSatisfied N c_full x = false := by
        rw [ctrlSatisfied_perm hperm, List.append_nil, ctrlSatisfied_append, hcef, Bool.false_and]
      rw [hfalse_R ht x s β hcef]
      have hrhs : (bsum (qs N) fun y => semTerm R' A [] y s β * (ctrlMat c_full M_op) y x) =
          bsum (qs N) fun y => if y = x then semTerm R' A [] x s β else 0 := by
        apply bsum_congr; intro y
        rw [ctrlMat_eq_id_of_false hcfull]
        by_cases hyx : y = x
        · subst hyx; simp
        · simp [hyx]
      rw [hrhs, bsum_ite_eq_const]
  | @ctx1 c f E ih =>
    intro ext Δ Ω A hperm hnd ht x s β hx
    cases f with
    | appL A₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      have hih : ∀ α : Asn A₀,
          semTerm (E.plug R) (.arr A₀ A) [] x s (append α.2 β.1, append α.1 β.2) =
            bsum (qs N) fun y =>
              semTerm (E.plug R') (.arr A₀ A) [] y s (append α.2 β.1, append α.1 β.2) *
                (ctrlMat c_full M_op) y x :=
        fun α => ih ext hperm hnd₁ h₁ x s _ hx
      have hterm : (asum A₀ fun α =>
            semTerm (E.plug R) (.arr A₀ A) [] x s (append α.2 β.1, append α.1 β.2) *
              semTerm M₂ A₀ [] x s α) =
          asum A₀ fun α => bsum (qs N) fun y =>
            (semTerm (E.plug R') (.arr A₀ A) [] y s (append α.2 β.1, append α.1 β.2) *
              semTerm M₂ A₀ [] y s α) * (ctrlMat c_full M_op) y x := by
        apply asum_congr; intro α
        rw [hih α, bsum_mul_right]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
            ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
          rw [semTerm_wire_sink_locality h₂ [] α hagree (fun _ _ => rfl)]
          grind
      rw [hterm, asum_bsum_comm]
      apply bsum_congr; intro y
      rw [asum_mul_right]
    | appR A₀ M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_app ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₂
      have hdisj1 : ∀ r ∈ Δ₁, r ∉ Δ_R' := fun r hr1 hrR => hdisj r hr1 (hsub2 r hrR)
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      have hih : ∀ α : Asn A₀,
          semTerm (E.plug R) A₀ [] x s α =
            bsum (qs N) fun y => semTerm (E.plug R') A₀ [] y s α * (ctrlMat c_full M_op) y x :=
        fun α => ih ext hperm hnd₂ h₂ x s α hx
      have hterm : (asum A₀ fun α =>
            semTerm M₁ (.arr A₀ A) [] x s (append α.2 β.1, append α.1 β.2) *
              semTerm (E.plug R) A₀ [] x s α) =
          asum A₀ fun α => bsum (qs N) fun y =>
            (semTerm M₁ (.arr A₀ A) [] y s (append α.2 β.1, append α.1 β.2) *
              semTerm (E.plug R') A₀ [] y s α) * (ctrlMat c_full M_op) y x := by
        apply asum_congr; intro α
        rw [hih α, bsum_mul_left]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hagree : ∀ r ∈ Δ₁, qRead r.val y = qRead r.val x := fun r hr =>
            ctrlMat_locality (hloc_R hR') hU r (hdisj1 r hr)
          rw [semTerm_wire_sink_locality h₁ [] _ hagree (fun _ _ => rfl)]
          grind
      rw [hterm, asum_bsum_comm]
      apply bsum_congr; intro y
      rw [asum_mul_right]
    | pairL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₁ h₁ x s _ hx, bsum_mul_right]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
        rw [semTerm_wire_sink_locality h₂ [] _ hagree (fun _ _ => rfl)]; grind
    | pairR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_pair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₂
      have hdisj1 : ∀ r ∈ Δ₁, r ∉ Δ_R' := fun r hr1 hrR => hdisj r hr1 (hsub2 r hrR)
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₂ h₂ x s _ hx, bsum_mul_left]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₁, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj1 r hr)
        rw [semTerm_wire_sink_locality h₁ [] _ hagree (fun _ _ => rfl)]; grind
    | seqL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₁ h₁ x s _ hx, bsum_mul_right]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
        rw [semTerm_wire_sink_locality h₂ [] _ hagree (fun _ _ => rfl)]; grind
    | seqR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, _, _, rfl, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_seq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₂
      have hdisj1 : ∀ r ∈ Δ₁, r ∉ Δ_R' := fun r hr1 hrR => hdisj r hr1 (hsub2 r hrR)
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₂ h₂ x s _ hx, bsum_mul_left]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₁, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj1 r hr)
        rw [semTerm_wire_sink_locality h₁ [] _ hagree (fun _ _ => rfl)]; grind
    | letUnitL M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₁ h₁ x s _ hx, bsum_mul_right]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
        rw [semTerm_wire_sink_locality h₂ [] _ hagree (fun _ _ => rfl)]; grind
    | letUnitR M₁ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_letUnit ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₂
      have hdisj1 : ∀ r ∈ Δ₁, r ∉ Δ_R' := fun r hr1 hrR => hdisj r hr1 (hsub2 r hrR)
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₂ h₂ x s _ hx, bsum_mul_left]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₁, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj1 r hr)
        rw [semTerm_wire_sink_locality h₁ [] _ hagree (fun _ _ => rfl)]; grind
    | letPairL A₀ B₀ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_letPair ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      have hterm : (asum (.tensor A₀ B₀) fun α =>
            semTerm (E.plug R) (.tensor A₀ B₀) [] x s α *
              semTerm M₂ A [⟨A₀, ((split α.1).1, (split α.2).1)⟩,
                ⟨B₀, ((split α.1).2, (split α.2).2)⟩] x s β) =
          asum (.tensor A₀ B₀) fun α => bsum (qs N) fun y =>
            (semTerm (E.plug R') (.tensor A₀ B₀) [] y s α *
              semTerm M₂ A [⟨A₀, ((split α.1).1, (split α.2).1)⟩,
                ⟨B₀, ((split α.1).2, (split α.2).2)⟩] y s β) * (ctrlMat c_full M_op) y x := by
        apply asum_congr; intro α
        rw [ih ext hperm hnd₁ h₁ x s α hx, bsum_mul_right]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
            ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
          rw [semTerm_wire_sink_locality h₂
            [⟨A₀, ((split α.1).1, (split α.2).1)⟩, ⟨B₀, ((split α.1).2, (split α.2).2)⟩]
            β hagree (fun _ _ => rfl)]; grind
      rw [hterm, asum_bsum_comm]
      apply bsum_congr; intro y
      rw [asum_mul_right]
    | letSeqL A₀ B₀ C₁ K₁ K₂ =>
      obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, Δ₁, Δ₂, Δ₂₁, Δ₂₂, Ω₁, Ω₂, _, _, C₂, rfl,
        hs, hΔ, _, _, hΔ₂, _, hM, h₁, h₂⟩ := hasCType_inv_letSeq ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E hM
      have hdisj21 : ∀ r ∈ Δ₂₁, r ∉ Δ_R' := fun r hr hrR =>
        hdisj r (hsub1 r hrR) (hΔ₂.mem_iff.mp (List.mem_append_left _ hr))
      have hdisj22 : ∀ r ∈ Δ₂₂, r ∉ Δ_R' := fun r hr hrR =>
        hdisj r (hsub1 r hrR) (hΔ₂.mem_iff.mp (List.mem_append_right _ hr))
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      have hterm : (asum (.seq A₀ B₀) fun α =>
            semTerm (E.plug R) (.seq A₀ B₀) [] x s α *
              (semTerm K₁ C₁ [⟨A₀, ((split α.1).1, (split α.2).1)⟩] x s ((split β.1).1, (split β.2).1) *
               semTerm K₂ C₂ [⟨B₀, ((split α.1).2, (split α.2).2)⟩] x s ((split β.1).2, (split β.2).2))) =
          asum (.seq A₀ B₀) fun α => bsum (qs N) fun y =>
            (semTerm (E.plug R') (.seq A₀ B₀) [] y s α *
              (semTerm K₁ C₁ [⟨A₀, ((split α.1).1, (split α.2).1)⟩] y s ((split β.1).1, (split β.2).1) *
               semTerm K₂ C₂ [⟨B₀, ((split α.1).2, (split α.2).2)⟩] y s ((split β.1).2, (split β.2).2))) *
            (ctrlMat c_full M_op) y x := by
        apply asum_congr; intro α
        rw [ih ext hperm hnd₁ hM x s α hx, bsum_mul_right]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hagree1 : ∀ r ∈ Δ₂₁, qRead r.val y = qRead r.val x := fun r hr =>
            ctrlMat_locality (hloc_R hR') hU r (hdisj21 r hr)
          have hagree2 : ∀ r ∈ Δ₂₂, qRead r.val y = qRead r.val x := fun r hr =>
            ctrlMat_locality (hloc_R hR') hU r (hdisj22 r hr)
          rw [semTerm_wire_sink_locality h₁ _ _ hagree1 (fun _ _ => rfl),
            semTerm_wire_sink_locality h₂ _ _ hagree2 (fun _ _ => rfl)]
          grind
      rw [hterm, asum_bsum_comm]
      apply bsum_congr; intro y
      rw [asum_mul_right]
    | await =>
      obtain ⟨_, _, rfl, h⟩ := hasCType_inv_await ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ih ext hperm hnd h x s β hx
    | assocL =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocL ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ih ext hperm hnd h x s _ hx
    | assocR =>
      obtain ⟨_, _, _, rfl, h⟩ := hasCType_inv_assocR ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ih ext hperm hnd h x s _ hx
    | interch =>
      obtain ⟨_, _, _, _, rfl, h⟩ := hasCType_inv_interch ht
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      exact ih ext hperm hnd h x s _ hx
    | qifCond M₁ M₀ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A₀, rfl, hs, hΔ, _, hc, h₁, h₀⟩ := hasCType_inv_qif ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E hc
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₁ hc x s _ hx, bsum_mul_right]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
        split
        · rw [semTerm_wire_sink_locality h₀ [] _ hagree (fun _ _ => rfl)]; grind
        · rw [semTerm_wire_sink_locality h₁ [] _ hagree (fun _ _ => rfl)]; grind
    | sinkArg ζ M₂ =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, _, _, _, hs, hΔ, _, _, h₁, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨hnd₁, _, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨Δ_R', Ω_R', B', hR', hsub1⟩ := ctrlCtx_hole_mem E h₁
      have hdisj2 : ∀ r ∈ Δ₂, r ∉ Δ_R' := fun r hr2 hrR => hdisj r (hsub1 r hrR) hr2
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₁ h₁ x s _ hx, bsum_mul_right]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hagree : ∀ r ∈ Δ₂, qRead r.val y = qRead r.val x := fun r hr =>
          ctrlMat_locality (hloc_R hR') hU r (hdisj2 r hr)
        rw [semTerm_wire_sink_locality h₂ [] _ hagree (fun _ _ => rfl)]; grind
    | sinkBody ζ q =>
      obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, _, _, _, hs, hΔ, _, _, hw, h₂⟩ := hasCType_inv_sink ht
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
      obtain ⟨_, _, hqp, rfl⟩ := hasCType_inv_wire hw
      obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₂
      have hq_not : q ∉ Δ_R' := fun hqR =>
        hdisj q (hqp.mem_iff.mp (List.mem_cons_self ..)) (hsub2 q hqR)
      simp only [CtrlCtx.plug, UnaryFrame.plug, semTerm]
      rw [ih ext hperm hnd₂ h₂ x s β hx, bsum_mul_left]
      apply bsum_congr; intro y
      by_cases hU : (ctrlMat c_full M_op) y x = 0
      · simp [hU]
      · have hqy := ctrlMat_locality (hloc_R hR') hU q hq_not
        rw [hqy]; grind
  | @qifThen c' q E M₀ ih =>
    intro ext Δ Ω A hperm hnd ht x s β hx
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A₀, rfl, hs, hΔ, _, hw, h₁, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
    obtain ⟨_, _, hqp, rfl⟩ := hasCType_inv_wire hw
    obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₁
    have hq_not : q ∉ Δ_R' := fun hqR =>
      hdisj q (hqp.mem_iff.mp (List.mem_cons_self ..)) (hsub2 q hqR)
    simp only [CtrlCtx.plug] at ht ⊢
    by_cases hqx : (qRead q.val x).val = 0
    · have hq0 : qRead q.val x = 0 := Fin.ext hqx
      have hmem : (q, true) ∈ c_full := hperm.mem_iff.mpr (by simp)
      have hcfalse : ctrlSatisfied N c_full x = false :=
        ctrlSatisfied_eq_false_of_mem hmem (by simp [hqx])
      have hrhs : (bsum (qs N) fun y =>
            semTerm (.qif (.wire q) (E.plug R') M₀) (.seq A₀ Q) [] y s β *
              (ctrlMat c_full M_op) y x) =
          semTerm (.qif (.wire q) (E.plug R') M₀) (.seq A₀ Q) [] x s β := by
        have hc : ∀ y, semTerm (.qif (.wire q) (E.plug R') M₀) (.seq A₀ Q) [] y s β *
            (ctrlMat c_full M_op) y x =
            if y = x then semTerm (.qif (.wire q) (E.plug R') M₀) (.seq A₀ Q) [] x s β else 0 := by
          intro y
          rw [ctrlMat_eq_id_of_false hcfalse]
          by_cases hyx : y = x <;> simp [hyx]
        rw [bsum_congr hc, bsum_ite_eq_const]
      rw [hrhs]
      simp only [semTerm, hq0]
      by_cases hb : (split β.1).2.1 = 0
      · simp [hb]
      · simp [hb]
    · have hqx1 : (qRead q.val x).val = 1 := by
        have := (qRead q.val x).isLt; omega
      have hq1 : qRead q.val x = 1 := Fin.ext hqx1
      have hx' : ctrlSatisfied N ((q, true) :: ext) x = true := by
        simp [ctrlSatisfied, hqx1, hx]
      have hperm' : List.Perm c_full (c_extra ++ c' ++ ((q, true) :: ext)) :=
        hperm.trans (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            List.Perm.append_left c_extra ((perm_pull_mid [(q, true)] c' ext).symm))
      have hih := ih ((q, true) :: ext) hperm' hnd₂ h₁ x s ((split β.1).1, (split β.2).1) hx'
      simp only [semTerm]
      by_cases hb : (split β.1).2.1 = 0
      · simp only [hb, ite_true, hq1]
        have hne1 : (0 : Fin 2) ≠ 1 := by decide
        have hsum : (bsum (qs N) fun y =>
            ((if (0 : Fin 2) = qRead q.val y then (1 : K) else 0) *
              semTerm M₀ A₀ [] y s ((split β.1).1, (split β.2).1)) *
            (ctrlMat c_full M_op) y x) = 0 := by
          have hz : ∀ y, ((if (0 : Fin 2) = qRead q.val y then (1 : K) else 0) *
              semTerm M₀ A₀ [] y s ((split β.1).1, (split β.2).1)) *
              (ctrlMat c_full M_op) y x = 0 := by
            intro y
            by_cases hU : (ctrlMat c_full M_op) y x = 0
            · simp [hU]
            · have hqy := (ctrlMat_locality (hloc_R hR') hU q hq_not).trans hq1
              simp [hqy, hne1]
          rw [bsum_congr hz, bsum_zero]
        simp only [hne1, ite_false, K_zero_mul]
        rw [← hsum]
        apply bsum_congr; intro y; grind
      · simp only [hb, ite_false]
        have hb1 : (split β.1).2.1 = 1 := by
          have := (split β.1).2.1.isLt; exact Fin.ext (by omega)
        simp only [hb1, hq1, ite_true, K_one_mul]
        rw [hih]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hqy := (ctrlMat_locality (hloc_R hR') hU q hq_not).trans hq1
          simp [hqy]
  | @qifElse c' q M₁ E ih =>
    intro ext Δ Ω A hperm hnd ht x s β hx
    obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A₀, rfl, hs, hΔ, _, hw, h₁, h₀⟩ := hasCType_inv_qif ht
    obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
    obtain ⟨_, hnd₂, hdisj⟩ := nodup_disjoint_append hΔ hnd
    obtain ⟨_, _, hqp, rfl⟩ := hasCType_inv_wire hw
    obtain ⟨Δ_R', Ω_R', B', hR', hsub2⟩ := ctrlCtx_hole_mem E h₀
    have hq_not : q ∉ Δ_R' := fun hqR =>
      hdisj q (hqp.mem_iff.mp (List.mem_cons_self ..)) (hsub2 q hqR)
    simp only [CtrlCtx.plug] at ht ⊢
    by_cases hqx : (qRead q.val x).val = 0
    · have hq0 : qRead q.val x = 0 := Fin.ext hqx
      have hx' : ctrlSatisfied N ((q, false) :: ext) x = true := by
        simp [ctrlSatisfied, hqx, hx]
      have hperm' : List.Perm c_full (c_extra ++ c' ++ ((q, false) :: ext)) :=
        hperm.trans (by
          simpa only [List.append_assoc, List.cons_append, List.nil_append] using
            List.Perm.append_left c_extra ((perm_pull_mid [(q, false)] c' ext).symm))
      have hih := ih ((q, false) :: ext) hperm' hnd₂ h₀ x s ((split β.1).1, (split β.2).1) hx'
      simp only [semTerm]
      by_cases hb : (split β.1).2.1 = 0
      · simp only [hb, ite_true, hq0, K_one_mul]
        rw [hih]
        apply bsum_congr; intro y
        by_cases hU : (ctrlMat c_full M_op) y x = 0
        · simp [hU]
        · have hqy := (ctrlMat_locality (hloc_R hR') hU q hq_not).trans hq0
          simp [hqy]
      · simp only [hb, ite_false, hq0, K_zero_mul]
        have hsum : (bsum (qs N) fun y =>
            ((if (split β.1).2.1 = qRead q.val y then (1 : K) else 0) *
              semTerm M₁ A₀ [] y s ((split β.1).1, (split β.2).1)) *
            (ctrlMat c_full M_op) y x) = 0 := by
          have hz : ∀ y, ((if (split β.1).2.1 = qRead q.val y then (1 : K) else 0) *
              semTerm M₁ A₀ [] y s ((split β.1).1, (split β.2).1)) *
              (ctrlMat c_full M_op) y x = 0 := by
            intro y
            by_cases hU : (ctrlMat c_full M_op) y x = 0
            · simp [hU]
            · have hqy := (ctrlMat_locality (hloc_R hR') hU q hq_not).trans hq0
              simp [hqy, hb]
          rw [bsum_congr hz, bsum_zero]
        rw [← hsum]
        apply bsum_congr; intro y; grind
    · have hqx1 : (qRead q.val x).val = 1 := by
        have := (qRead q.val x).isLt; omega
      have hq1 : qRead q.val x = 1 := Fin.ext hqx1
      have hmem : (q, false) ∈ c_full := hperm.mem_iff.mpr (by simp)
      have hcfalse : ctrlSatisfied N c_full x = false :=
        ctrlSatisfied_eq_false_of_mem hmem (by simp [hqx1])
      have hrhs : (bsum (qs N) fun y =>
            semTerm (.qif (.wire q) M₁ (E.plug R')) (.seq A₀ Q) [] y s β *
              (ctrlMat c_full M_op) y x) =
          semTerm (.qif (.wire q) M₁ (E.plug R')) (.seq A₀ Q) [] x s β := by
        have hc : ∀ y, semTerm (.qif (.wire q) M₁ (E.plug R')) (.seq A₀ Q) [] y s β *
            (ctrlMat c_full M_op) y x =
            if y = x then semTerm (.qif (.wire q) M₁ (E.plug R')) (.seq A₀ Q) [] x s β else 0 := by
          intro y
          rw [ctrlMat_eq_id_of_false hcfalse]
          by_cases hyx : y = x <;> simp [hyx]
        rw [bsum_congr hc, bsum_ite_eq_const]
      rw [hrhs]
      simp only [semTerm, hq1]
      by_cases hb : (split β.1).2.1 = 0
      · simp [hb]
      · simp [hb]

theorem ctrlStep_sound {N S : Nat}
    {st st' : CtrlConfig K N S} (hstep : CtrlStep K N S st st')
    {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty}
    (hnd : Δ.Nodup) (ht : HasCType N S [] Δ Ω st.term A)
    (s : Basis (qs S)) (β : Asn A) :
    (semConfig st.term A st.state s β : K) = semConfig st'.term A st'.state s β := by
  cases hstep with
  | @ctxStep c E st_r st_r' hloc =>
    cases hloc with
    | beta =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, h₂⟩ := hasCType_inv_app hR
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨B', hB', hbody⟩ := hasCType_inv_lam h₁
      cases hB'
      simp only [semTerm, dite_true, Basis.split_append]
      rw [semTerm_subst0 (K := K) h₂ hbody [] x' s' γ']
      apply asum_congr; intro α
      grind
    | letUnit =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      simp only [semTerm, K_one_mul]
    | letPair =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, h₂⟩ := hasCType_inv_letPair hR
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨Γ₁₁, Γ₁₂, _, _, _, _, _, _, heq, hs₁, _, _, hv₁, hv₂⟩ := hasCType_inv_pair h₁
      cases heq
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
      simp only [semTerm]
      exact (semTerm_substPair hv₁ hv₂ h₂ x' s' γ').symm
    | letSeq =>
      rename_i ψ A_l B_l C₁_l V₁ V₂ K₁ K₂ _ _
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, _, _, _, _, _, _, _, _, C₂, rfl,
        hs, _, _, hs₂, _, _, hM, h₁, h₂⟩ := hasCType_inv_letSeq hR
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
      obtain ⟨Γ₁₁, Γ₁₂, _, _, _, _, _, _, heq, hs₁, _, _, hv₁, hv₂⟩ := hasCType_inv_seq hM
      cases heq
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₁
      simp only [semTerm, asum_seq_eq, Basis.split_append]
      rw [semTerm_subst0 (K := K) hv₁ h₁ [] x' s' ((split γ'.1).1, (split γ'.2).1),
        semTerm_subst0 (K := K) hv₂ h₂ [] x' s' ((split γ'.1).2, (split γ'.2).2)]
      rw [asum_mul_right]
      apply asum_congr; intro α₁
      rw [asum_mul_left]
      apply asum_congr; intro α₂
      grind
    | awaitSeq =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, rfl, _⟩ := hasCType_inv_await hR
      rfl
    | assocL =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, rfl, _⟩ := hasCType_inv_assocL hR
      simp only [semTerm, Ty.ports, Basis.unassoc, Basis.split_append]
      grind
    | assocR =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, rfl, _⟩ := hasCType_inv_assocR hR
      simp only [semTerm, Ty.ports, Basis.assoc, Basis.split_append]
      grind
    | interch =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, rfl, _⟩ := hasCType_inv_interch hR
      simp only [semTerm, Ty.ports, Basis.mid, Basis.split_append]
      grind
    | letSeqQif =>
      rename_i ψ A_q B_q C₁_q q M₁ M₀ K₁ K₂ _
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨Γ₁, Γ₂, Γ₂₁, Γ₂₂, _, _, _, _, _, _, _, _, C₂, rfl,
        hs, _, _, hs₂, _, _, hM, h₁, h₂⟩ := hasCType_inv_letSeq hR
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs₂
      obtain ⟨Γq, Γm, _, _, _, _, A_qif, heq, hsq, _, _, _, hm₁, hm₀⟩ :=
        hasCType_inv_qif hM
      cases heq
      obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hsq
      simp only [semTerm, asum_seq_eq, Basis.split_append]
      rw [asum_comm A_q Q]
      have hlhs : ∀ (α₂ : Asn Q),
          asum A_q (fun α₁ =>
            ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
              if α₂.1.1 = 0 then semTerm M₀ A_q [] x' s' α₁ else semTerm M₁ A_q [] x' s' α₁) *
            (semTerm K₁ C₁_q [⟨A_q, α₁⟩] x' s' ((split γ'.1).1, (split γ'.2).1) *
             semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2))) =
          ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
            (if α₂.1.1 = 0
             then semTerm (K₁.subst0 M₀) C₁_q [] x' s' ((split γ'.1).1, (split γ'.2).1)
             else semTerm (K₁.subst0 M₁) C₁_q [] x' s' ((split γ'.1).1, (split γ'.2).1))) *
            semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2) := by
        intro α₂
        have hstep : ∀ α₁ : Asn A_q,
            ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
              if α₂.1.1 = 0 then semTerm M₀ A_q [] x' s' α₁ else semTerm M₁ A_q [] x' s' α₁) *
            (semTerm K₁ C₁_q [⟨A_q, α₁⟩] x' s' ((split γ'.1).1, (split γ'.2).1) *
             semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2)) =
            ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
              semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2)) *
              ((if α₂.1.1 = 0 then semTerm M₀ A_q [] x' s' α₁ else semTerm M₁ A_q [] x' s' α₁) *
               semTerm K₁ C₁_q [⟨A_q, α₁⟩] x' s' ((split γ'.1).1, (split γ'.2).1)) := by
          intro α₁; grind
        rw [asum_congr hstep, ← asum_mul_left]
        have hs₀ := semTerm_subst0 (K := K) hm₀ h₁ [] x' s' ((split γ'.1).1, (split γ'.2).1)
        have hs₁ := semTerm_subst0 (K := K) hm₁ h₁ [] x' s' ((split γ'.1).1, (split γ'.2).1)
        by_cases h0 : α₂.1.1 = 0
        · simp only [h0, ite_true]
          rw [← hs₀]
          grind
        · simp only [h0, ite_false]
          rw [← hs₁]
          grind
      have hrhs : ∀ (α₂ : Asn Q),
          asum C₁_q (fun α₁ =>
            ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
              if α₂.1.1 = 0 then semTerm (K₁.subst0 M₀) C₁_q [] x' s' α₁
              else semTerm (K₁.subst0 M₁) C₁_q [] x' s' α₁) *
            ((if ((split γ'.1).1, (split γ'.2).1) = α₁ then (1 : K) else 0) *
              semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2))) =
          ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
            (if α₂.1.1 = 0
             then semTerm (K₁.subst0 M₀) C₁_q [] x' s' ((split γ'.1).1, (split γ'.2).1)
             else semTerm (K₁.subst0 M₁) C₁_q [] x' s' ((split γ'.1).1, (split γ'.2).1))) *
            semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2) := by
        intro α₂
        have hfact : ∀ α₁ : Asn C₁_q,
            ((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
              if α₂.1.1 = 0 then semTerm (K₁.subst0 M₀) C₁_q [] x' s' α₁
              else semTerm (K₁.subst0 M₁) C₁_q [] x' s' α₁) *
            ((if ((split γ'.1).1, (split γ'.2).1) = α₁ then (1 : K) else 0) *
              semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2)) =
            (if ((split γ'.1).1, (split γ'.2).1) = α₁ then (1 : K) else 0) *
              (((if α₂.1.1 = qRead q.val x' then (1 : K) else 0) *
                if α₂.1.1 = 0 then semTerm (K₁.subst0 M₀) C₁_q [] x' s' α₁
                else semTerm (K₁.subst0 M₁) C₁_q [] x' s' α₁) *
              semTerm K₂ C₂ [⟨Q, α₂⟩] x' s' ((split γ'.1).2, (split γ'.2).2)) := by
          intro α₁; grind
        rw [asum_congr hfact, asum_ite_eq]
      rw [asum_congr hlhs]
      rw [asum_comm C₁_q Q]
      simp only [List.getElem?_cons_zero, dite_true]
      rw [asum_congr hrhs]
    | sinkPairL | sinkPairR =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hasCType_inv_pair hR
      simp only [semTerm]; grind
    | sinkSeqL | sinkSeqR =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, _, _, _, _, rfl, _⟩ := hasCType_inv_seq hR
      simp only [semTerm]; grind
    | sinkLetSeq =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, rfl, _⟩ := hasCType_inv_letSeq hR
      simp only [semTerm, asum_mul_left]
      apply asum_congr; intro α; grind
    | sinkAwait =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, rfl, _⟩ := hasCType_inv_await hR
      simp only [semTerm]
    | sinkAssocL =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, rfl, _⟩ := hasCType_inv_assocL hR
      simp only [semTerm]
    | sinkAssocR =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, rfl, _⟩ := hasCType_inv_assocR hR
      simp only [semTerm]
    | sinkInterch =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, rfl, _⟩ := hasCType_inv_interch hR
      simp only [semTerm]
    | sinkQifCond =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      obtain ⟨_, _, _, _, _, _, _, rfl, _⟩ := hasCType_inv_qif hR
      simp only [semTerm]; grind
    | sinkAppL | sinkAppR | sinkLetUnitL | sinkLetUnitR | sinkLetPair | sinkSink | sinkSwap =>
      simp only [semConfig]; apply bsum_congr; intro x; congr 1
      refine ctrlCtx_sound_pure E ht (fun hR x' s' γ' => ?_) x s β
      simp only [semTerm]
      first
      | grind
      | (rw [asum_mul_left]; apply asum_congr; intro α; grind)
      | (rw [asum_mul_right]; apply asum_congr; intro α; grind)
    | ctrlGate hwire hlen hnd_ws hdisj =>
      rename_i ψ A_g k cir V ws
      have hterm : ∀ x, (semTerm (E.plug (.app A_g (.gate k cir) V)) A [] x s β : K) =
          bsum (qs N) fun y => semTerm (E.plug V) A [] y s β *
            ctrlMat c (circGateMat ws cir hlen) y x := by
        intro x
        refine ctrlCtx_sound_op c [] (circGateMat ws cir hlen) (.app A_g (.gate k cir) V) V
          (fun hR y x' hne r hr => by
            obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, _, _, hs, hΔ, _, h₁, h₂⟩ := hasCType_inv_app hR
            obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
            obtain ⟨_, _, rfl, rfl⟩ := hasCType_inv_gate h₁
            obtain ⟨_, hp_ws, _⟩ := hasCType_cWireTuple hwire h₂
            have hr_ws : r ∉ ws := fun hw => hr (hΔ.mem_iff.mp (List.mem_append_right _ (hp_ws.mem_iff.mpr hw)))
            exact circGateMat_locality cir hlen hne r hr_ws)
          (fun hR x' s' γ' _ => by
            obtain ⟨Γ₁, Γ₂, _, _, _, _, hs, _, _, h₁, h₂⟩ := hasCType_inv_app hR
            obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
            obtain ⟨_, heq_g, _, _⟩ := hasCType_inv_gate h₁
            cases heq_g
            obtain ⟨_, _⟩ := hasCType_cWireTuple hwire h₂
            have heqV := cWireTuple_of_cWireTuple? hwire
            rw [← heqV]
            have hV_val : ∀ (α : Asn (qTupleTy k)),
                (semTerm (cWireTuple ws) (qTupleTy k) [] x' s' α : K) =
                  if Basis.flat α.1 = Basis.flat (hlen ▸ gatherWires ws x' : Basis (qs k)) then 1 else 0 := by
              intro α
              subst hlen
              simpa [Basis.flat_cast_ports] using semTerm_cWireTuple (K := K) ws x' s' α
            simp only [semTerm, dite_true, and_self]
            have hden : ∀ (α : Asn (qTupleTy k)),
                ((Circ.toCircuit cir).denote
                    (qTupleTy_ports_true k ▸ (split (append α.2 γ'.1)).2)
                    (qTupleTy_ports_true k ▸ (split (append α.1 γ'.2)).1) : K) *
                  semTerm (cWireTuple ws) (qTupleTy k) [] x' s' α =
                (if (qTupleTy_ports_true k ▸ α.1 : Basis (qs k)) = hlen ▸ gatherWires ws x' then 1 else 0) *
                  (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x') := by
              intro α
              rw [hV_val α]
              have hf : Basis.flat α.1 = Basis.flat (hlen ▸ gatherWires ws x' : Basis (qs k)) ↔
                  (qTupleTy_ports_true k ▸ α.1 : Basis (qs k)) = hlen ▸ gatherWires ws x' := by
                constructor
                · intro h
                  exact basis_eq_of_flat_eq (by rw [Basis.flat_cast_ports]; exact h)
                · intro h
                  rw [← Basis.flat_cast_ports (qTupleTy_ports_true k) α.1, h]
              simp only [hf]
              by_cases hc : (qTupleTy_ports_true k ▸ α.1 : Basis (qs k)) = hlen ▸ gatherWires ws x'
              · simp only [hc, ite_true, K_mul_one, K_one_mul]
                have h2 : (split (append α.2 γ'.1)).2 = γ'.1 := by simp [Basis.split_append]
                have h1 : (split (append α.1 γ'.2)).1 = α.1 := by simp [Basis.split_append]
                rw [h2, h1, hc]
              · simp [hc]
            have hlhs : asum (qTupleTy k) (fun α =>
                  ((Circ.toCircuit cir).denote
                    (qTupleTy_ports_true k ▸ (split (append α.2 γ'.1)).2)
                    (qTupleTy_ports_true k ▸ (split (append α.1 γ'.2)).1) : K) *
                  semTerm (cWireTuple ws) (qTupleTy k) [] x' s' α) =
                (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x') := by
              rw [asum_congr hden]
              unfold asum
              have hp : (qTupleTy k).ports false = [] := qTupleTy_ports_false k
              have hinner : ∀ b₁ : Basis ((qTupleTy k).ports true),
                  bsum ((qTupleTy k).ports false) (fun _ =>
                    (if (qTupleTy_ports_true k ▸ b₁ : Basis (qs k)) = hlen ▸ gatherWires ws x' then (1 : K) else 0) *
                      (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x')) =
                  if b₁ = (qTupleTy_ports_true k).symm ▸ (hlen ▸ gatherWires ws x') then
                    (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x')
                  else 0 := by
                intro b₁
                have hconst : ∀ _ : Basis ((qTupleTy k).ports false),
                    ((if (qTupleTy_ports_true k ▸ b₁ : Basis (qs k)) = hlen ▸ gatherWires ws x' then (1 : K) else 0) *
                      (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x')) =
                    if b₁ = (qTupleTy_ports_true k).symm ▸ (hlen ▸ gatherWires ws x') then
                      (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x')
                    else 0 := by
                  intro _
                  simp only [cast_eq_symm (qTupleTy_ports_true k)]
                  split <;> simp
                rw [bsum_congr hconst]
                have hub : ∃ u : Basis ((qTupleTy k).ports false), ∀ v : Basis ((qTupleTy k).ports false), v = u := by
                  rw [hp]; exact ⟨(), fun () => rfl⟩
                obtain ⟨u, hu⟩ := hub
                have hus := bsum_ite_eq_const u
                  (if b₁ = (qTupleTy_ports_true k).symm ▸ (hlen ▸ gatherWires ws x') then
                    ((Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x') : K)
                  else 0)
                have hif : (bsum ((qTupleTy k).ports false) fun v =>
                    if v = u then
                      if b₁ = (qTupleTy_ports_true k).symm ▸ (hlen ▸ gatherWires ws x') then
                        ((Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x') : K)
                      else 0
                    else 0) =
                    (bsum ((qTupleTy k).ports false) fun _ =>
                    if b₁ = (qTupleTy_ports_true k).symm ▸ (hlen ▸ gatherWires ws x') then
                      ((Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x') : K)
                    else 0) :=
                  bsum_congr fun v => by simp [hu v]
                exact hif.symm.trans hus
              rw [bsum_congr hinner, bsum_ite_eq_const]
            rw [hlhs]
            let y₀ : Basis (qs N) := scatterWires ws (hlen ▸ (qTupleTy_ports_true k ▸ γ'.1 : Basis (qs k))) x'
            have hrhs : ∀ y : Basis (qs N),
                (semTerm (cWireTuple ws) (qTupleTy k) [] y s' γ' : K) * circGateMat ws cir hlen y x' =
                  if y = y₀ then
                    (Circ.toCircuit cir).denote (qTupleTy_ports_true k ▸ γ'.1) (hlen ▸ gatherWires ws x')
                  else 0 := by
              intro y
              unfold circGateMat
              by_cases hout : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x'
              · rw [ite_eq_left hout]
                have hVal : (semTerm (cWireTuple ws) (qTupleTy k) [] y s' γ' : K) =
                    if y = y₀ then 1 else 0 := by
                  subst hlen
                  simpa [Basis.flat_cast_ports] using
                    show (semTerm (cWireTuple ws) (qTupleTy ws.length) [] y s' γ' : K) =
                        if y = scatterWires ws (qTupleTy_ports_true ws.length ▸ γ'.1) x' then 1 else 0 by
                      rw [semTerm_cWireTuple (K := K)]
                      by_cases hy : y = scatterWires ws (qTupleTy_ports_true ws.length ▸ γ'.1) x'
                      · subst hy
                        rw [gatherWires_scatterWires ws hnd_ws, Basis.flat_cast_ports, ite_eq_left rfl, ite_eq_left rfl]
                      · have hne : Basis.flat γ'.1 ≠ Basis.flat (gatherWires ws y) := by
                          intro hfl
                          apply hy
                          apply scatterWires_unique hnd_ws hout
                          exact basis_eq_of_flat_eq (by rw [Basis.flat_cast_ports]; exact hfl.symm)
                        simp [hy, hne]
                rw [hVal]
                by_cases hy : y = y₀
                · subst hy
                  rw [ite_eq_left rfl, ite_eq_left rfl, K_one_mul]
                  have hgy : hlen ▸ gatherWires ws y₀ = qTupleTy_ports_true k ▸ γ'.1 := by
                    subst hlen
                    exact gatherWires_scatterWires ws hnd_ws _ x'
                  rw [hgy]
                · simp [hy]
              · simp only [hout, ite_false, K_mul_zero]
                have hne : y ≠ y₀ := by
                  intro hy; subst hy
                  exact hout (fun r hr => qRead_scatterWires_not_mem ws _ x' hr)
                simp [hne]
            rw [bsum_congr hrhs, bsum_ite_eq_const])
          (fun _ _ _ _ hf => by simp [ctrlSatisfied] at hf)
          E [] (by simp) hnd ht x s β rfl
      simp only [semConfig, hterm, bsum_mul_right]
      rw [bsum_comm]
      apply bsum_congr; intro y
      rw [Mat.mul_apply, bsum_mul_left]
      apply bsum_congr; intro x
      grind
    | ctrlPermMerge hready hlen hnd_ws hperm_ws hdisj =>
      rename_i ψ q M₁ M₀ s₀ ws₀ ws₁ V₀
      simp only [readyQifMerge?] at hready
      split at hready
      · rename_i hcond
        simp only [Bool.and_eq_true, beq_iff_eq] at hcond
        split at hready
        · rename_i b₁ b₀ hb₁ hb₀
          split at hready
          · rename_i hchecks
            cases hready
            simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchecks
            let s0 := (stripSinks M₀).1
            let V0 := (stripSinks M₀).2
            have hq_not_ws : q ∉ (s0.map Prod.snd ++ b₀) := by
              simpa [s0, List.contains_eq_mem] using hchecks.2
            have hs_map : (stripSinks M₁).1.map Prod.fst = s0.map Prod.fst := hcond.1.2
            have hsh : sameGroundShape (stripSinks M₁).2 V0 = true := hcond.2
            have hterm : ∀ x, (semTerm (E.plug (.qif (.wire q) M₁ M₀)) A [] x s β : K) =
                bsum (qs N) fun y =>
                  semTerm (E.plug (wrapSinks s0 (.seq V0 (.wire q)))) A [] y s β *
                    ctrlMat ((q, true) :: c) (permWiresMat (s0.map Prod.snd ++ b₀) ((stripSinks M₁).1.map Prod.snd ++ b₁) hlen) y x := by
              intro x
              refine ctrlCtx_sound_op ((q, true) :: c) [(q, true)]
                (permWiresMat (s0.map Prod.snd ++ b₀) ((stripSinks M₁).1.map Prod.snd ++ b₁) hlen)
                (.qif (.wire q) M₁ M₀) (wrapSinks s0 (.seq V0 (.wire q)))
                (fun hR y x' hne r hr => by
                  obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A_qif, _, hs, hΔ, _, hw, _, h₀⟩ := hasCType_inv_qif hR
                  obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
                  have ⟨hp_ws, _⟩ := hasCType_stripSinks_ground_seq q h₀ hb₀
                  have hr_ws : r ∉ (s0.map Prod.snd ++ b₀) := fun hmem =>
                    hr (hΔ.mem_iff.mp (List.mem_append_right _ (hp_ws.mem_iff.mp hmem)))
                  exact permWiresMat_locality hlen hne r hr_ws)
                (fun hR x' s' γ' hfull => by
                  obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A_qif, heq, hs, _, _, _, _, _⟩ := hasCType_inv_qif hR
                  cases heq
                  obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
                  have hqx : (qRead q.val x').val = 1 := by
                    simp only [ctrlSatisfied, Bool.and_eq_true, beq_iff_eq] at hfull
                    simpa using hfull.1
                  have hq1 : qRead q.val x' = 1 := Fin.ext hqx
                  let y₀ := permWires (s0.map Prod.snd ++ b₀) ((stripSinks M₁).1.map Prod.snd ++ b₁) hlen x'
                  have hperm_ite : ∀ y,
                      (semTerm (wrapSinks s0 (.seq V0 (.wire q))) (A_qif.seq Q) [] y s' γ' : K) *
                        permWiresMat (s0.map Prod.snd ++ b₀) ((stripSinks M₁).1.map Prod.snd ++ b₁) hlen y x' =
                      if y = y₀ then
                        (semTerm (wrapSinks s0 (.seq V0 (.wire q))) (A_qif.seq Q) [] y₀ s' γ' : K)
                      else (0 : K) := by
                    intro y
                    unfold permWiresMat Mat.ofFun Mat.monomial
                    by_cases hy : y = y₀
                    · subst hy; simp [y₀]
                    · have hne : y₀ ≠ y := fun h => hy h.symm
                      simp [y₀, hy, hne]
                  rw [bsum_congr hperm_ite, bsum_ite_eq_const]
                  have hwb_all : wireBits (s0.map Prod.snd ++ b₀) y₀ =
                      wireBits ((stripSinks M₁).1.map Prod.snd ++ b₁) x' :=
                    wireBits_permWires hnd_ws hlen x'
                  have hlen1 : ((stripSinks M₁).1.map Prod.snd).length = (s0.map Prod.snd).length := by
                    simp only [List.length_map]
                    have := congrArg List.length hs_map
                    simpa only [List.length_map] using this
                  rw [wireBits_append, wireBits_append] at hwb_all
                  have hwb := List.append_inj hwb_all (by simp [wireBits_length, hlen1])
                  have hqy₀ : qRead q.val y₀ = 1 :=
                    (qRead_scatterWires_not_mem (s0.map Prod.snd ++ b₀)
                      (hlen ▸ gatherWires ((stripSinks M₁).1.map Prod.snd ++ b₁) x') x' hq_not_ws).trans hq1
                  rw [semTerm_wrapSinks]
                  have hstrip1 : wrapSinks (stripSinks M₁).1 (stripSinks M₁).2 = M₁ := wrapSinks_stripSinks M₁
                  conv => lhs; rw [← hstrip1]
                  simp only [semTerm]
                  rw [semTerm_wrapSinks,
                    sinkPred_eq_of_wireBits s0 (stripSinks M₁).1 s' hs_map hwb.1,
                    hq1, hqy₀]
                  by_cases hsp : sinkPred (stripSinks M₁).1 x' s' = true
                  · rw [ite_eq_left hsp, ite_eq_left hsp]
                    by_cases hb : (split γ'.1).2.1 = 0
                    · simp [hb]
                    · have hb1 : (split γ'.1).2.1 = 1 := by
                        have := (split γ'.1).2.1.isLt; exact Fin.ext (by omega)
                      have hne0 : (1 : Fin 2) ≠ 0 := by decide
                      simp only [hb1, hne0, ite_true, ite_false, K_one_mul, K_mul_one]
                      exact (semTerm_sameGroundShape_eq hsh hb₁ hb₀ hwb.2 A_qif s' _).symm
                  · by_cases hb : (split γ'.1).2.1 = 0 <;> simp [hsp, hb])
                (fun hR x' s' γ' hcex => by
                  obtain ⟨Γ₁, Γ₂, Δ₁, Δ₂, Ω₁, Ω₂, A_qif, heq, hs, _, _, _, _, _⟩ := hasCType_inv_qif hR
                  cases heq
                  obtain ⟨rfl, rfl⟩ := splitOpt_nil_inv hs
                  have hqx : (qRead q.val x').val = 0 := by
                    simp only [ctrlSatisfied, Bool.and_true, ite_true, beq_eq_false_iff_ne] at hcex
                    have := (qRead q.val x').isLt; omega
                  have hq0 : qRead q.val x' = 0 := Fin.ext hqx
                  have hstrip0 : wrapSinks s0 V0 = M₀ := wrapSinks_stripSinks M₀
                  rw [← hstrip0]
                  simp only [semTerm, hq0]
                  rw [semTerm_wrapSinks, semTerm_wrapSinks]
                  simp only [semTerm, hq0]
                  by_cases hsp : sinkPred s0 x' s' = true
                  · rw [ite_eq_left hsp, ite_eq_left hsp]
                    by_cases hb : (split γ'.1).2.1 = 0
                    · simp [hb]
                    · simp [hb]
                  · by_cases hb : (split γ'.1).2.1 = 0 <;> simp [hsp, hb])
                E [] (by simp only [List.append_nil, List.cons_append]; exact .refl _) hnd ht x s β rfl
            simp only [semConfig, hterm, bsum_mul_right]
            rw [bsum_comm]
            apply bsum_congr; intro y
            rw [Mat.mul_apply, bsum_mul_left]
            apply bsum_congr; intro x
            grind
          · cases hready
        · cases hready
      · cases hready

theorem ctrlStar_sound {N S : Nat}
    {st st' : CtrlConfig K N S} (hstar : CtrlStar K N S st st')
    {Δ : List (Fin N)} {Ω : List (Fin S)} {A : Ty}
    (hnd : Δ.Nodup) (ht : HasCType N S [] Δ Ω st.term A)
    (s : Basis (qs S)) (β : Asn A) :
    (semConfig st.term A st.state s β : K) = semConfig st'.term A st'.state s β := by
  induction hstar with
  | refl _ => rfl
  | step hstep _ ih =>
    have ht' := ctrlStep_preserves_typing hstep ht
    exact (ctrlStep_sound hstep hnd ht s β).trans (ih ht')

end ConfigSoundness

/-! ## Sparse simulation bridge and higher-order SWITCH verification -/

section SimBridgeAndSwitch

/-- Every sparse entry in `v` has flat basis index strictly below `2 ^ N`. -/
def ValidSVec {K : Type} (N : Nat) (v : Sim.SVec K) : Prop :=
  ∀ e ∈ v, e.1 < 2 ^ N

theorem addEntry_mem_fst {K : Type} [Scalar K] [CliffordT K] [DecidableEq K] (e : Nat × K) :
    ∀ (v : Sim.SVec K) {f : Nat × K},
    f ∈ Sim.addEntry e v → f.1 = e.1 ∨ ∃ g ∈ v, g.1 = f.1
  | [], f, hf => by
    simp only [Sim.addEntry, List.mem_singleton] at hf
    left; subst hf; rfl
  | g :: gs, f, hf => by
    simp only [Sim.addEntry] at hf
    split at hf
    · rcases List.mem_cons.mp hf with hfeq | hf'
      · right; exact ⟨g, List.mem_cons_self .., (congrArg Prod.fst hfeq).symm⟩
      · right; exact ⟨f, List.mem_cons_of_mem _ hf', rfl⟩
    · rcases List.mem_cons.mp hf with rfl | hf'
      · right; exact ⟨f, List.mem_cons_self .., rfl⟩
      · rcases addEntry_mem_fst e gs hf' with hfe | ⟨h, hh, hhf⟩
        · exact Or.inl hfe
        · exact Or.inr ⟨h, List.mem_cons_of_mem _ hh, hhf⟩

theorem foldr_addEntry_mem_fst {K : Type} [Scalar K] [CliffordT K] [DecidableEq K] :
    ∀ (v init : Sim.SVec K) {f : Nat × K},
    f ∈ v.foldr Sim.addEntry init → (∃ e ∈ v, e.1 = f.1) ∨ (∃ g ∈ init, g.1 = f.1)
  | [], init, f, hf => Or.inr ⟨f, hf, rfl⟩
  | a :: v, init, f, hf => by
    simp only [List.foldr_cons] at hf
    rcases addEntry_mem_fst a (v.foldr Sim.addEntry init) hf with hfa | ⟨g, hg, hgf⟩
    · exact Or.inl ⟨a, List.mem_cons_self .., hfa.symm⟩
    · rcases foldr_addEntry_mem_fst v init hg with ⟨e, he, heg⟩ | ⟨g', hg', hgg⟩
      · exact Or.inl ⟨e, List.mem_cons_of_mem _ he, heg.trans hgf⟩
      · exact Or.inr ⟨g', hg', hgg.trans hgf⟩

theorem mem_merge_fst {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {v : Sim.SVec K} {f : Nat × K}
    (hf : f ∈ Sim.merge v) : ∃ e ∈ v, e.1 = f.1 := by
  simp only [Sim.merge, List.mem_filter] at hf
  rcases foldr_addEntry_mem_fst v [] hf.1 with ⟨e, he, hef⟩ | ⟨_, hm, _⟩
  · exact ⟨e, he, hef⟩
  · simp at hm

theorem mem_mergeIf_fst {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    (b : Bool) {v : Sim.SVec K} {f : Nat × K}
    (hf : f ∈ Sim.mergeIf b v) : ∃ e ∈ v, e.1 = f.1 := by
  cases b
  · exact ⟨f, hf, rfl⟩
  · exact mem_merge_fst hf

theorem enc_lt_bound {a b c D L H : Nat} (ha : a < H) (hb : b < D) (hc : c < L) :
    (a * D + b) * L + c < H * (D * L) := by
  have h1 : a * D + b < H * D := by
    calc a * D + b < a * D + D := Nat.add_lt_add_left hb (a * D)
      _ = (a + 1) * D := by rw [Nat.succ_mul]
      _ ≤ H * D := Nat.mul_le_mul_right D ha
  calc (a * D + b) * L + c < (a * D + b) * L + L := Nat.add_lt_add_left hc _
    _ = (a * D + b + 1) * L := by rw [Nat.succ_mul]
    _ ≤ H * D * L := Nat.mul_le_mul_right L h1
    _ = H * (D * L) := Nat.mul_assoc H D L

theorem Circuit.ys_prod_pos : ∀ {xs ys : Ports}, Circuit xs ys → 0 < xs.prod → 0 < ys.prod
  | _, _, .id _, h => h
  | _, _, .gate g, _ => by
    rw [Gate.ports_eq g, qs_prod]
    exact Nat.pow_pos (by decide)
  | _, _, .bswap _ _, h => by
    simp only [List.prod_append, Nat.mul_comm] at h ⊢
    exact h
  | _, _, .regroup _ _ h, hx => by rw [← h]; exact hx
  | _, _, .comp c₁ c₂, hx => Circuit.ys_prod_pos c₂ (Circuit.ys_prod_pos c₁ hx)
  | _, _, .par c₁ c₂, hx => by
    simp only [List.prod_append] at hx ⊢
    exact Nat.mul_pos
      (Circuit.ys_prod_pos c₁ (Nat.pos_of_mul_pos_right hx))
      (Circuit.ys_prod_pos c₂ (Nat.pos_of_mul_pos_left hx))
  | _, _, .mux c₀ _, hx => by
    simp only [List.prod_append, List.prod_singleton] at hx ⊢
    exact Nat.mul_pos (Circuit.ys_prod_pos c₀ (Nat.pos_of_mul_pos_right hx)) (by decide)

private theorem repl_sub_add {a q D m b r L : Nat} (h : a = (q * D + m) * L + r) :
    a - m * L + b * L = (q * D + b) * L + r := by
  rw [h, Nat.add_mul, Nat.add_mul]; omega

theorem Sim_run_lt {K : Type} [Scalar K] [CliffordT K] [DecidableEq K] :
    ∀ {xs ys : Ports} (cir : Circuit xs ys) (L H : Nat) (v : Sim.SVec K),
    0 < L → 0 < xs.prod →
    (∀ e ∈ v, e.1 < H * xs.prod * L) →
    ∀ f ∈ Sim.run cir L v, f.1 < H * ys.prod * L
  | _, _, .id _, _, _, _, _, _, hv, f, hf => hv f hf
  | _, _, .gate g, L, H, v, hL, _, hv, f, hf => by
    simp only [Sim.run] at hf
    obtain ⟨f', hf', hfeq⟩ := mem_mergeIf_fst (Sim.spreads g) hf
    rw [← hfeq]
    simp only [List.mem_flatMap, List.mem_map] at hf'
    obtain ⟨e, hev, g', hg', rfl⟩ := hf'
    have he := hv e hev
    have hD : 0 < g.ports.prod := by rw [Gate.ports_eq g, qs_prod]; exact Nat.pow_pos (by decide)
    have hm : e.1 / L % g.ports.prod < g.ports.prod := Nat.mod_lt _ hD
    have hg_lt : g'.1 < g.ports.prod := Sim.gateAct_lt g (e.1 / L % g.ports.prod) hm e.2 g' hg'
    have heDL : e.1 / L / g.ports.prod < H :=
      (Nat.div_lt_iff_lt_mul hD).mpr ((Nat.div_lt_iff_lt_mul hL).mpr he)
    have hsub := repl_sub_add (b := g'.1) (Sim.enc_decomp e.1 g.ports.prod L)
    rw [hsub, Nat.mul_assoc]
    exact enc_lt_bound heDL hg_lt (Nat.mod_lt e.1 hL)
  | _, _, .bswap xs ys, L, H, v, hL, hxs, hv, f, hf => by
    simp only [Sim.run] at hf
    have hp : (xs ++ ys).prod = (ys ++ xs).prod := by
      simp only [List.prod_append, Nat.mul_comm]
    split at hf
    · rw [← hp]; exact hv f hf
    · simp only [List.mem_map] at hf
      obtain ⟨e, hev, rfl⟩ := hf
      have he := hv e hev
      simp only [List.prod_append] at he hxs ⊢
      have hX : 0 < xs.prod := Nat.pos_of_mul_pos_right hxs
      have hY : 0 < ys.prod := Nat.pos_of_mul_pos_left hxs
      have hXY : 0 < xs.prod * ys.prod := Nat.mul_pos hX hY
      have hm_lt : e.1 / L % (xs.prod * ys.prod) < xs.prod * ys.prod := Nat.mod_lt _ hXY
      have hsw : e.1 / L % (xs.prod * ys.prod) % ys.prod * xs.prod +
          e.1 / L % (xs.prod * ys.prod) / ys.prod < ys.prod * xs.prod := by
        have h := Sim.swap_lt (X := xs.prod) (Y := ys.prod) hY hm_lt
        simpa only [Nat.mul_comm xs.prod ys.prod] using h
      have he_div : e.1 / L / (xs.prod * ys.prod) < H :=
        (Nat.div_lt_iff_lt_mul hXY).mpr ((Nat.div_lt_iff_lt_mul hL).mpr he)
      have hsub := repl_sub_add
        (b := e.1 / L % (xs.prod * ys.prod) % ys.prod * xs.prod +
          e.1 / L % (xs.prod * ys.prod) / ys.prod)
        (Sim.enc_decomp e.1 (xs.prod * ys.prod) L)
      have hsub' : e.1 - e.1 / L % (xs.prod * ys.prod) * L +
          (e.1 / L % (xs.prod * ys.prod) % ys.prod * xs.prod +
            e.1 / L % (xs.prod * ys.prod) / ys.prod) * L =
          (e.1 / L / (xs.prod * ys.prod) * (ys.prod * xs.prod) +
            (e.1 / L % (xs.prod * ys.prod) % ys.prod * xs.prod +
             e.1 / L % (xs.prod * ys.prod) / ys.prod)) * L + e.1 % L := by
        simpa only [Nat.mul_comm xs.prod ys.prod] using hsub
      rw [hsub', Nat.mul_assoc]
      exact enc_lt_bound he_div hsw (Nat.mod_lt e.1 hL)
  | _, _, .regroup _ _ h, _, _, v, _, _, hv, f, hf => by
    rw [← h]; exact hv f hf
  | _, _, .comp c₁ c₂, L, H, v, hL, hxs, hv, f, hf => by
    simp only [Sim.run] at hf
    have hys1 := Circuit.ys_prod_pos c₁ hxs
    exact Sim_run_lt c₂ L H (Sim.run c₁ L v) hL hys1 (Sim_run_lt c₁ L H v hL hxs hv) f hf
  | _, _, .par (xs := xs) (us := us) (vs := vs) c₁ c₂, L, H, v, hL, hxs, hv, f, hf => by
    simp only [Sim.run] at hf
    simp only [List.prod_append] at hxs
    have hxs1 : 0 < xs.prod := Nat.pos_of_mul_pos_right hxs
    have hus : 0 < us.prod := Nat.pos_of_mul_pos_left hxs
    have hvs : 0 < vs.prod := Circuit.ys_prod_pos c₂ hus
    have hv' : ∀ g ∈ Sim.run c₂ L v, g.1 < H * xs.prod * (L * vs.prod) := by
      intro g hg
      have hg2 := Sim_run_lt c₂ L (H * xs.prod) v hL hus
        (fun e he => by simpa [List.prod_append, Nat.mul_assoc] using hv e he) g hg
      have hmul : H * xs.prod * vs.prod * L = H * xs.prod * (L * vs.prod) := by
        rw [Nat.mul_assoc (H * xs.prod) vs.prod L, Nat.mul_comm vs.prod L]
      rw [← hmul]
      exact hg2
    have hf1 := Sim_run_lt c₁ (L * vs.prod) H (Sim.run c₂ L v) (Nat.mul_pos hL hvs) hxs1 hv' f hf
    simpa [List.prod_append, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hf1
  | _, _, .mux (xs := xs) (ys := ys) c₀ c₁, L, H, v, hL, hxs, hv, f, hf => by
    simp only [Sim.run, List.mem_append] at hf
    simp only [List.prod_append, List.prod_singleton] at hxs hv ⊢
    have hxs' : 0 < xs.prod := Nat.pos_of_mul_pos_right hxs
    have hL2 : 0 < 2 * L := Nat.mul_pos (by decide) hL
    have hv' : ∀ e ∈ v, e.1 < H * xs.prod * (2 * L) := by
      intro e he
      simpa only [Nat.mul_assoc] using hv e he
    rcases hf with hf0 | hf1
    · have hf' := Sim_run_lt c₀ (2 * L) H _ hL2 hxs' (fun e he => hv' e (List.mem_filter.mp he).1) f hf0
      simpa only [Nat.mul_assoc] using hf'
    · have hf' := Sim_run_lt c₁ (2 * L) H _ hL2 hxs' (fun e he => hv' e (List.mem_filter.mp he).1) f hf1
      simpa only [Nat.mul_assoc] using hf'

theorem Sim_apply_lt {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {xs ys : Ports} (cir : Circuit xs ys) (v : Sim.SVec K)
    (hxs : 0 < xs.prod) (hv : ∀ e ∈ v, e.1 < xs.prod) :
    ∀ f ∈ Sim.apply cir v, f.1 < ys.prod := by
  intro f hf
  obtain ⟨f', hf', hfeq⟩ := mem_merge_fst hf
  rw [← hfeq]
  have hr := Sim_run_lt cir 1 1 v Nat.one_pos hxs
    (fun e he => by simpa only [Nat.one_mul, Nat.mul_one] using hv e he) f' hf'
  simpa only [Nat.one_mul, Nat.mul_one] using hr

theorem ValidSVec_applyCtrlGateSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N k : Nat} (c : List (Fin N × Bool)) (ws : List (Fin N)) (cir : Circ k)
    (hw : ws.length = k) {v : Sim.SVec K} (hv : ValidSVec N v) :
    ValidSVec N (applyCtrlGateSim N c ws cir v) := by
  intro f hf
  unfold applyCtrlGateSim at hf
  obtain ⟨f', hf', hfeq⟩ := mem_merge_fst hf
  rw [← hfeq]
  simp only [List.mem_append, List.mem_filter, List.mem_flatMap, List.mem_map] at hf'
  rcases hf' with ⟨hfv, _⟩ | ⟨e, he, out, hout, rfl⟩
  · exact hv f' hfv
  · have hex : e.1 < (qs N).prod := by rw [qs_prod]; exact hv e he.1
    let x : Basis (qs N) := Basis.unflat (qs N) ⟨e.1, hex⟩
    have hx : Basis.flat x = e.1 := Basis.flat_unflat (qs N) ⟨e.1, hex⟩
    have hinp : gatherFlat N ws e.1 < (qs k).prod := by
      rw [← hx, gatherFlat_flat, qs_prod, ← hw]
      exact flat_qs_lt _
    have hk : 0 < (qs k).prod := by rw [qs_prod]; exact Nat.pow_pos (by decide)
    have hout_lt : out.1 < (qs ws.length).prod := by
      rw [hw]
      exact Sim_apply_lt (Circ.toCircuit cir) [(gatherFlat N ws e.1, e.2)] hk
        (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hinp) out hout
    let u : Basis (qs ws.length) := Basis.unflat (qs ws.length) ⟨out.1, hout_lt⟩
    have hu : Basis.flat u = out.1 := Basis.flat_unflat (qs ws.length) ⟨out.1, hout_lt⟩
    rw [← hu, ← hx, scatterFlat_flat, ← qs_prod]
    exact Basis.flat_lt _

theorem ValidSVec_applyCtrlPermSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N : Nat} (c : List (Fin N × Bool)) (ws₀ ws₁ : List (Fin N))
    (hlen : ws₁.length = ws₀.length) {v : Sim.SVec K} (hv : ValidSVec N v) :
    ValidSVec N (applyCtrlPermSim N c ws₀ ws₁ v) := by
  intro f hf
  unfold applyCtrlPermSim at hf
  obtain ⟨f', hf', hfeq⟩ := mem_merge_fst hf
  rw [← hfeq]
  simp only [List.mem_map] at hf'
  obtain ⟨e, he, rfl⟩ := hf'
  split
  · have hex : e.1 < (qs N).prod := by rw [qs_prod]; exact hv e he
    let x : Basis (qs N) := Basis.unflat (qs N) ⟨e.1, hex⟩
    have hx : Basis.flat x = e.1 := Basis.flat_unflat (qs N) ⟨e.1, hex⟩
    rw [← hx, permFlat_flat ws₀ ws₁ hlen x, ← qs_prod]
    exact Basis.flat_lt _
  · exact hv e he

theorem lsum_filter {K α : Type} [Lean.Grind.CommRing K]
    (l : List α) (p : α → Bool) (f : α → K) :
    lsum (l.filter p) f = lsum l (fun a => if p a then f a else 0) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.filter_cons, lsum_cons]
    cases hp : p a
    · simp only [Bool.false_eq_true, ite_false, K_zero_add, ih]
    · simp only [ite_true, lsum_cons, ih]

theorem bsum_flat_eq_eval {K : Type} [Scalar K] {xs : Ports}
    (x₀ : Basis xs) (F : Basis xs → K) :
    bsum xs (fun x => if Basis.flat x₀ = Basis.flat x then F x else 0) = F x₀ := by
  have h : ∀ x : Basis xs,
      (if Basis.flat x₀ = Basis.flat x then F x else 0) =
      if x₀ = x then F x else 0 := by
    intro x
    by_cases he : x₀ = x
    · subst he; simp
    · have hne : Basis.flat x₀ ≠ Basis.flat x := fun hf =>
        he (Basis.toFin_injective (Fin.ext hf))
      simp [he, hne]
  rw [bsum_congr h, bsum_ite_eq']

theorem Sim_get_map_scatter {K : Type} [Scalar K] {N : Nat}
    (ws : List (Fin N)) (hnd : ws.Nodup) (x y : Basis (qs N)) :
    ∀ (w : Sim.SVec K), (∀ f ∈ w, f.1 < (qs ws.length).prod) →
    Sim.get (w.map fun out => (scatterFlat N ws out.1 (Basis.flat x), out.2)) (Basis.flat y) =
      if ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x then
        Sim.get w (Basis.flat (gatherWires ws y))
      else 0
  | [], _ => by simp [Sim.get]
  | f :: fs, hw => by
    have ih := Sim_get_map_scatter ws hnd x y fs (fun g hg => hw g (List.mem_cons_of_mem _ hg))
    simp only [List.map_cons, Sim.get, List.foldr_cons] at ih ⊢
    rw [ih]
    have hf := hw f (List.mem_cons_self ..)
    let u : Basis (qs ws.length) := Basis.unflat (qs ws.length) ⟨f.1, hf⟩
    have hu : Basis.flat u = f.1 := Basis.flat_unflat (qs ws.length) ⟨f.1, hf⟩
    have hsc : scatterFlat N ws f.1 (Basis.flat x) = Basis.flat (scatterWires ws u x) := by
      rw [← hu, scatterFlat_flat]
    rw [hsc]
    by_cases hout : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hout), ite_eq_left_of_eq_true _ _ (eq_true hout)]
      by_cases heq : Basis.flat (scatterWires ws u x) = Basis.flat y
      · have hsy : scatterWires ws u x = y := Basis.toFin_injective (Fin.ext heq)
        have hug : u = gatherWires ws y := by
          subst hsy; exact (gatherWires_scatterWires ws hnd u x).symm
        have hfg : f.1 = Basis.flat (gatherWires ws y) := by rw [← hu, hug]
        simp [heq, hfg]
      · have hne : f.1 ≠ Basis.flat (gatherWires ws y) := by
          intro hfg; apply heq
          have hug : u = gatherWires ws y := Basis.toFin_injective (Fin.ext (hu.trans hfg))
          rw [hug, ← scatterWires_unique hnd hout rfl]
        simp [heq, hne]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hout), ite_eq_right_of_eq_false _ _ (eq_false hout)]
      have hne : Basis.flat (scatterWires ws u x) ≠ Basis.flat y := by
        intro heq; apply hout
        have hsy := Basis.toFin_injective (Fin.ext heq)
        subst hsy
        intro r hr
        exact qRead_scatterWires_not_mem ws u x hr
      simp [hne]

theorem ctrlSatisfied_eq_false_of_disagree {N : Nat}
    {c : List (Fin N × Bool)} {ws : List (Fin N)} {y x : Basis (qs N)}
    (hdisj : ∀ qb ∈ c, qb.1 ∉ ws)
    (hagree : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x) :
    ctrlSatisfied N c y = ctrlSatisfied N c x :=
  ctrlSatisfied_congr c fun q hq => hagree q.1 (hdisj _ hq)

theorem circGateMat_eq_zero_of_ctrl_ne {K : Type} [Scalar K] [GateInterp K] {N k : Nat}
    {c : List (Fin N × Bool)} {ws : List (Fin N)} (cir : Circ k) (hw : ws.length = k)
    (hdisj : ∀ qb ∈ c, qb.1 ∉ ws) {y x : Basis (qs N)}
    (hy : ctrlSatisfied N c y = true) (hx : ctrlSatisfied N c x = false) :
    (circGateMat ws cir hw y x : K) = 0 := by
  have hne : ∃ r : Fin N, r ∉ ws ∧ qRead r.val y ≠ qRead r.val x := by
    induction c with
    | nil => simp [ctrlSatisfied] at hx
    | cons qb rest ih =>
      simp only [ctrlSatisfied, Bool.and_eq_true, Bool.and_eq_false_iff] at hy hx
      rcases hx with hx0 | hxrest
      · refine ⟨qb.1, hdisj qb (List.mem_cons_self ..), ?_⟩
        intro heq
        rw [heq] at hy
        rw [hy.1] at hx0
        cases hx0
      · exact ih (fun qb' h => hdisj qb' (List.mem_cons_of_mem _ h)) hy.2 hxrest
  obtain ⟨r, hr_ws, hr_ne⟩ := hne
  unfold circGateMat
  have hnot : ¬(∀ r' : Fin N, r' ∉ ws → qRead r'.val y = qRead r'.val x) := fun h =>
    hr_ne (h r hr_ws)
  simp [hnot]

theorem Sim_toVec_applyCtrlGateSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N k : Nat} (c : List (Fin N × Bool)) (ws : List (Fin N)) (cir : Circ k)
    (hw : ws.length = k) (hnd : ws.Nodup) (hdisj : ∀ qb ∈ c, qb.1 ∉ ws)
    {v : Sim.SVec K} (hv : ValidSVec N v) :
    Sim.toVec (qs N) (applyCtrlGateSim N c ws cir v) =
      ctrlMat c (circGateMat ws cir hw) ⬝ Sim.toVec (qs N) v := by
  ext y
  show Sim.get (applyCtrlGateSim N c ws cir v) (Basis.flat y) =
    bsum (qs N) fun x => ctrlMat c (circGateMat ws cir hw) y x * Sim.get v (Basis.flat x)
  unfold applyCtrlGateSim
  rw [Sim.get_merge, Sim.get_append, Sim.get_flatMap]
  rw [Sim.get_eq_lsum (v := v.filter _), lsum_filter, lsum_filter]
  simp only [Sim.get_eq_lsum (v := v)]
  have hrhs : (bsum (qs N) fun x =>
        ctrlMat c (circGateMat ws cir hw) y x * lsum v (fun e => if e.1 = Basis.flat x then e.2 else 0)) =
      lsum v (fun e => bsum (qs N) fun x =>
        if e.1 = Basis.flat x then ctrlMat c (circGateMat ws cir hw) y x * e.2 else 0) := by
    have h1 : ∀ x : Basis (qs N),
        ctrlMat c (circGateMat ws cir hw) y x * lsum v (fun e => if e.1 = Basis.flat x then e.2 else 0) =
        lsum v (fun e => if e.1 = Basis.flat x then ctrlMat c (circGateMat ws cir hw) y x * e.2 else 0) := by
      intro x
      rw [lsum_mul_left]
      apply lsum_congr; intro e _
      by_cases he : e.1 = Basis.flat x <;> simp [he]
    rw [bsum_congr h1]
    unfold bsum
    rw [lsum_comm]
  rw [hrhs]
  have hlhs_split :
      lsum v (fun e => if !ctrlMatchFlat N c e.1 then (if e.1 = Basis.flat y then e.2 else 0) else 0) +
      lsum v (fun e => if ctrlMatchFlat N c e.1 then
          Sim.get ((Sim.apply (Circ.toCircuit cir) [(gatherFlat N ws e.1, e.2)]).map fun out =>
            (scatterFlat N ws out.1 e.1, out.2)) (Basis.flat y)
        else 0) =
      lsum v (fun e =>
        (if !ctrlMatchFlat N c (Basis.flat y) then (if e.1 = Basis.flat y then e.2 else 0) else 0) +
        (if ctrlMatchFlat N c e.1 then
          Sim.get ((Sim.apply (Circ.toCircuit cir) [(gatherFlat N ws e.1, e.2)]).map fun out =>
            (scatterFlat N ws out.1 e.1, out.2)) (Basis.flat y)
        else 0)) := by
    rw [← lsum_add]
    apply lsum_congr; intro e _
    congr 1
    by_cases he : e.1 = Basis.flat y
    · rw [he]
    · simp [he]
  rw [hlhs_split]
  apply lsum_congr
  intro e hev
  have hex : e.1 < (qs N).prod := by rw [qs_prod]; exact hv e hev
  let x₀ : Basis (qs N) := Basis.unflat (qs N) ⟨e.1, hex⟩
  have hx₀ : Basis.flat x₀ = e.1 := Basis.flat_unflat (qs N) ⟨e.1, hex⟩
  have hsum : (bsum (qs N) fun x =>
        if e.1 = Basis.flat x then ctrlMat c (circGateMat ws cir hw) y x * e.2 else 0) =
      ctrlMat c (circGateMat ws cir hw) y x₀ * e.2 := by
    rw [← hx₀]
    exact bsum_flat_eq_eval x₀ (fun x => ctrlMat c (circGateMat ws cir hw) y x * e.2)
  rw [hsum]
  have hcm_y : ctrlMatchFlat N c (Basis.flat y) = ctrlSatisfied N c y :=
    ctrlSatisfied_eq_ctrlMatchFlat c y
  have hcm_x : ctrlMatchFlat N c e.1 = ctrlSatisfied N c x₀ := by
    rw [← hx₀]; exact ctrlSatisfied_eq_ctrlMatchFlat c x₀
  rw [hcm_y, hcm_x, ← hx₀]
  have hinp : gatherFlat N ws (Basis.flat x₀) = Basis.flat (gatherWires ws x₀) :=
    gatherFlat_flat ws x₀
  have hinp_lt : gatherFlat N ws (Basis.flat x₀) < (qs k).prod := by
    rw [hinp, qs_prod, ← hw]; exact flat_qs_lt _
  have hk : 0 < (qs k).prod := by rw [qs_prod]; exact Nat.pow_pos (by decide)
  have hlt_sub : ∀ f ∈ Sim.apply (Circ.toCircuit cir) [(gatherFlat N ws (Basis.flat x₀), e.2)],
      f.1 < (qs ws.length).prod := by
    intro f hf; rw [hw]
    exact Sim_apply_lt (Circ.toCircuit cir) [(gatherFlat N ws (Basis.flat x₀), e.2)] hk
      (fun a ha => by simp only [List.mem_singleton] at ha; subst ha; exact hinp_lt) f hf
  have hsc' := Sim_get_map_scatter ws hnd x₀ y
    (Sim.apply (Circ.toCircuit cir) [(gatherFlat N ws (Basis.flat x₀), e.2)]) hlt_sub
  cases hcy : ctrlSatisfied N c y <;> cases hcx : ctrlSatisfied N c x₀
  · simp only [Bool.not_false, ite_true, Bool.false_eq_true, ite_false, K_add_zero]
    rw [ctrlMat_eq_id_of_false hcx]
    by_cases hyx : y = x₀
    · subst hyx; simp [K_one_mul]
    · have hne : Basis.flat x₀ ≠ Basis.flat y := fun h =>
        hyx (Basis.toFin_injective (Fin.ext h.symm))
      simp [hyx, hne]
  · simp only [Bool.not_false, ite_true]
    unfold ctrlMat; simp only [hcx, ite_true]
    have hzero : Sim.get ((Sim.apply (Circ.toCircuit cir)
          [(gatherFlat N ws (Basis.flat x₀), e.2)]).map fun out =>
          (scatterFlat N ws out.1 (Basis.flat x₀), out.2)) (Basis.flat y) = 0 := by
      rw [hsc']
      split
      · rename_i hagree
        have hce := ctrlSatisfied_eq_false_of_disagree hdisj hagree
        rw [hcy, hcx] at hce; contradiction
      · rfl
    rw [hzero, K_add_zero]
    by_cases hyx : y = x₀
    · subst hyx; rw [hcy] at hcx; contradiction
    · have hne : Basis.flat x₀ ≠ Basis.flat y := fun h =>
        hyx (Basis.toFin_injective (Fin.ext h.symm))
      have hc0 : (circGateMat ws cir hw y x₀ : K) = 0 := by
        unfold circGateMat
        have hnot : ¬(∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x₀) := fun h => by
          have hce := ctrlSatisfied_eq_false_of_disagree hdisj h
          rw [hcy, hcx] at hce; contradiction
        simp [hnot]
      simp [hne, hc0]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, K_zero_add]
    rw [ctrlMat_eq_id_of_false hcx]
    have hyx : y ≠ x₀ := by intro e; subst e; rw [hcy] at hcx; cases hcx
    simp [hyx]
  · simp only [Bool.not_true, Bool.false_eq_true, ite_false, K_zero_add, ite_true]
    unfold ctrlMat
    simp only [hcx, ite_true]
    rw [hsc']
    unfold circGateMat
    by_cases hagree : ∀ r : Fin N, r ∉ ws → qRead r.val y = qRead r.val x₀
    · rw [ite_eq_left_of_eq_true _ _ (eq_true hagree), ite_eq_left_of_eq_true _ _ (eq_true hagree)]
      have hget := Sim.apply_get (Circ.toCircuit cir) [(gatherFlat N ws (Basis.flat x₀), e.2)] 0
        (hw ▸ gatherWires ws y)
      simp only [Nat.zero_mul, Nat.zero_add, Basis.flat_cast_qs] at hget
      rw [hget]
      have hterm : ∀ z : Basis (qs k),
          ((Circ.toCircuit cir).denote (hw ▸ gatherWires ws y) z : K) *
            Sim.get [(gatherFlat N ws (Basis.flat x₀), e.2)] (Basis.flat z) =
          if z = (hw ▸ gatherWires ws x₀) then
            ((Circ.toCircuit cir).denote (hw ▸ gatherWires ws y) (hw ▸ gatherWires ws x₀) : K) * e.2
          else 0 := by
        intro z
        rw [Sim.get_single]
        rw [hinp, ← Basis.flat_cast_qs hw (gatherWires ws x₀)]
        by_cases hz : z = (hw ▸ gatherWires ws x₀)
        · subst hz; simp
        · have hne : Basis.flat (hw ▸ gatherWires ws x₀) ≠ Basis.flat z := fun h =>
            hz (Basis.toFin_injective (Fin.ext h.symm))
          simp [hz, hne]
      rw [bsum_congr hterm, bsum_ite_eq]
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hagree),
        ite_eq_right_of_eq_false _ _ (eq_false hagree), K_zero_mul]

theorem Sim_toVec_applyCtrlPermSim {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N : Nat} (c : List (Fin N × Bool)) (ws₀ ws₁ : List (Fin N))
    (hlen : ws₁.length = ws₀.length) (hdisj : ∀ qb ∈ c, qb.1 ∉ ws₀)
    {v : Sim.SVec K} (hv : ValidSVec N v) :
    Sim.toVec (qs N) (applyCtrlPermSim N c ws₀ ws₁ v) =
      ctrlMat c (permWiresMat ws₀ ws₁ hlen) ⬝ Sim.toVec (qs N) v := by
  ext y
  show Sim.get (applyCtrlPermSim N c ws₀ ws₁ v) (Basis.flat y) =
    bsum (qs N) fun x => ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * Sim.get v (Basis.flat x)
  unfold applyCtrlPermSim
  rw [Sim.get_merge, Sim.get_map]
  simp only [Sim.get_eq_lsum (v := v)]
  have hrhs : (bsum (qs N) fun x =>
        ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * lsum v (fun e => if e.1 = Basis.flat x then e.2 else 0)) =
      lsum v (fun e => bsum (qs N) fun x =>
        if e.1 = Basis.flat x then ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * e.2 else 0) := by
    have h1 : ∀ x : Basis (qs N),
        ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * lsum v (fun e => if e.1 = Basis.flat x then e.2 else 0) =
        lsum v (fun e => if e.1 = Basis.flat x then ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * e.2 else 0) := by
      intro x
      rw [lsum_mul_left]
      apply lsum_congr; intro e _
      by_cases he : e.1 = Basis.flat x <;> simp [he]
    rw [bsum_congr h1]
    unfold bsum
    rw [lsum_comm]
  rw [hrhs]
  apply lsum_congr
  intro e hev
  have hex : e.1 < (qs N).prod := by rw [qs_prod]; exact hv e hev
  let x₀ : Basis (qs N) := Basis.unflat (qs N) ⟨e.1, hex⟩
  have hx₀ : Basis.flat x₀ = e.1 := Basis.flat_unflat (qs N) ⟨e.1, hex⟩
  have hsum : (bsum (qs N) fun x =>
        if e.1 = Basis.flat x then ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * e.2 else 0) =
      ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x₀ * e.2 := by
    rw [← hx₀]
    exact bsum_flat_eq_eval x₀ (fun x => ctrlMat c (permWiresMat ws₀ ws₁ hlen) y x * e.2)
  rw [hsum]
  have hcm_x : ctrlMatchFlat N c e.1 = ctrlSatisfied N c x₀ := by
    rw [← hx₀]; exact ctrlSatisfied_eq_ctrlMatchFlat c x₀
  have hcs_perm : ctrlSatisfied N c (permWires ws₀ ws₁ hlen x₀) = ctrlSatisfied N c x₀ := by
    apply ctrlSatisfied_congr c
    intro q hq
    exact qRead_scatterWires_not_mem ws₀ _ x₀ (hdisj _ hq)
  simp only [hcm_x]
  cases hcx : ctrlSatisfied N c x₀
  · simp only [Bool.false_eq_true, ite_false]
    rw [ctrlMat_eq_id_of_false hcx]
    by_cases hyx : y = x₀
    · subst hyx; simp [hx₀]
    · have hne : e.1 ≠ Basis.flat y := fun h =>
        hyx (Basis.toFin_injective (Fin.ext (h.symm.trans hx₀.symm)))
      simp [hyx, hne]
  · simp only [ite_true]
    rw [← hx₀, permFlat_flat ws₀ ws₁ hlen x₀]
    unfold ctrlMat; simp only [hcx, ite_true]
    unfold permWiresMat Mat.ofFun Mat.monomial
    by_cases hp : permWires ws₀ ws₁ hlen x₀ = y
    · subst hp; simp
    · have hne : Basis.flat (permWires ws₀ ws₁ hlen x₀) ≠ Basis.flat y := fun h =>
        hp (Basis.toFin_injective (Fin.ext h))
      simp [hp, hne]

/-- Compose an outer controlled context with an inner controlled context. -/
def _root_.Qif.OpSem.CtrlCtx.comp {N S : Nat} : {c₁ c₂ : List (Fin N × Bool)} →
    CtrlCtx N S c₁ → CtrlCtx N S c₂ → CtrlCtx N S (c₁ ++ c₂)
  | _, _, .hole, E₂ => E₂
  | _, _, .ctx1 f E₁, E₂ => .ctx1 f (E₁.comp E₂)
  | _, _, .qifThen q E₁ M₀, E₂ => .qifThen q (E₁.comp E₂) M₀
  | _, _, .qifElse q M₁ E₁, E₂ => .qifElse q M₁ (E₁.comp E₂)

theorem _root_.Qif.OpSem.CtrlCtx.plug_comp {N S : Nat} : ∀ {c₁ c₂ : List (Fin N × Bool)}
    (E₁ : CtrlCtx N S c₁) (E₂ : CtrlCtx N S c₂) (R : CTerm N S),
    (E₁.comp E₂).plug R = E₁.plug (E₂.plug R)
  | _, _, .hole, _, _ => rfl
  | _, _, .ctx1 _ E₁, E₂, R => congrArg _ (CtrlCtx.plug_comp E₁ E₂ R)
  | _, _, .qifThen _ E₁ _, E₂, R => congrArg (fun X => CTerm.qif _ X _) (CtrlCtx.plug_comp E₁ E₂ R)
  | _, _, .qifElse _ _ E₁, E₂, R => congrArg (CTerm.qif _ _) (CtrlCtx.plug_comp E₁ E₂ R)

theorem ctrlMat_perm {K : Type} [Lean.Grind.CommRing K] {N : Nat}
    {c₁ c₂ : List (Fin N × Bool)} (hp : List.Perm c₁ c₂) (M : Mat K (qs N) (qs N)) :
    ctrlMat c₁ M = ctrlMat c₂ M := by
  ext y x
  unfold ctrlMat
  rw [ctrlSatisfied_perm hp x]

theorem stepCtrlTerm?_sound_aux {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N S : Nat} :
    ∀ (M : CTerm N S) {c c_out : List (Fin N × Bool)}
      (E : CtrlCtx N S c_out) (_ : List.Perm c c_out)
      {v : Sim.SVec K} (_ : ValidSVec N v) {v' : Sim.SVec K} {M' : CTerm N S},
    stepCtrlTerm? c v M = some (v', M') →
    ValidSVec N v' ∧
      CtrlStep K N S ⟨E.plug M, Sim.toVec (qs N) v⟩ ⟨E.plug M', Sim.toVec (qs N) v'⟩
  | .var _, _, _, _, _, _, _, _, _, h => by simp [stepCtrlTerm?] at h
  | .wire _, _, _, _, _, _, _, _, _, h => by simp [stepCtrlTerm?] at h
  | .unit, _, _, _, _, _, _, _, _, h => by simp [stepCtrlTerm?] at h
  | .lam .., _, _, _, _, _, _, _, _, h => by simp [stepCtrlTerm?] at h
  | .gate .., _, _, _, _, _, _, _, _, h => by simp [stepCtrlTerm?] at h
  | .pair M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkPairL⟩
    | none =>
      simp only [ha1] at h
      cases ha2 : asSinkWire? M₂ with
      | some s2 =>
        rcases s2 with ⟨ζ, q, R⟩
        have hM₂ := asSinkWire?_eq_some ha2
        simp only [ha2] at h; cases h; subst hM₂
        exact ⟨hv, .ctxStep E .sinkPairR⟩
      | none =>
        simp only [ha2] at h
        cases hs1 : stepCtrlTerm? c v M₁ with
        | some res1 =>
          rcases res1 with ⟨v1, R1⟩
          simp only [hs1] at h; cases h
          have ih := stepCtrlTerm?_sound_aux M₁ (E.comp (.ctx1 (.pairL M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        | none =>
          simp only [hs1] at h
          cases hs2 : stepCtrlTerm? c v M₂ with
          | some res2 =>
            rcases res2 with ⟨v2, R2⟩
            simp only [hs2] at h; cases h
            have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.pairR M₁) .hole))
              (hperm.trans (by simp)) hv hs2
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs2] at h; cases h
  | .seq M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkSeqL⟩
    | none =>
      simp only [ha1] at h
      cases ha2 : asSinkWire? M₂ with
      | some s2 =>
        rcases s2 with ⟨ζ, q, R⟩
        have hM₂ := asSinkWire?_eq_some ha2
        simp only [ha2] at h; cases h; subst hM₂
        exact ⟨hv, .ctxStep E .sinkSeqR⟩
      | none =>
        simp only [ha2] at h
        cases hs1 : stepCtrlTerm? c v M₁ with
        | some res1 =>
          rcases res1 with ⟨v1, R1⟩
          simp only [hs1] at h; cases h
          have ih := stepCtrlTerm?_sound_aux M₁ (E.comp (.ctx1 (.seqL M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        | none =>
          simp only [hs1] at h
          cases hs2 : stepCtrlTerm? c v M₂ with
          | some res2 =>
            rcases res2 with ⟨v2, R2⟩
            simp only [hs2] at h; cases h
            have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.seqR M₁) .hole))
              (hperm.trans (by simp)) hv hs2
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs2] at h; cases h
  | .app A M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkAppL⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | lam A' body =>
        simp only at h
        by_cases hval : isCValBool M₂ = true
        · simp only [hval, ite_true] at h; cases h
          exact ⟨hv, .ctxStep E (.beta (isCValBool_eq_true_iff.mp hval))⟩
        · simp only [hval, Bool.false_eq_true, ite_false] at h
          cases ha2 : asSinkWire? M₂ with
          | some s2 =>
            rcases s2 with ⟨ζ, q, R⟩
            have hM₂ := asSinkWire?_eq_some ha2
            simp only [ha2] at h; cases h; subst hM₂
            exact ⟨hv, .ctxStep E .sinkAppR⟩
          | none =>
            simp only [ha2] at h
            cases hs2 : stepCtrlTerm? c v M₂ with
            | some res2 =>
              rcases res2 with ⟨v2, R2⟩
              simp only [hs2] at h; cases h
              have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.appR A (.lam A' body)) .hole))
                (hperm.trans (by simp)) hv hs2
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            | none => simp only [hs2] at h; cases h
      | gate k cir =>
        simp only at h
        cases hwt : cWireTuple? M₂ with
        | some ws =>
          simp only [hwt] at h
          split at h
          · rename_i hcond
            cases h
            simp only [Bool.and_eq_true, beq_iff_eq] at hcond
            have hlen : ws.length = k := hcond.1.1
            have hnd : ws.Nodup := nodupWires_eq_true_iff.mp hcond.1.2
            have hdisj_c : ∀ qb ∈ c, qb.1 ∉ ws := ctrlDisjointBool_eq_true_iff.mp hcond.2
            have hdisj_out : ∀ qb ∈ c_out, qb.1 ∉ ws := fun qb hmem =>
              hdisj_c qb (hperm.mem_iff.mpr hmem)
            refine ⟨ValidSVec_applyCtrlGateSim c ws cir hlen hv, ?_⟩
            rw [Sim_toVec_applyCtrlGateSim c ws cir hlen hnd hdisj_c hv, ctrlMat_perm hperm]
            exact .ctxStep E (.ctrlGate hwt hlen hnd hdisj_out)
          · cases h
        | none =>
          simp only [hwt] at h
          cases ha2 : asSinkWire? M₂ with
          | some s2 =>
            rcases s2 with ⟨ζ, q, R⟩
            have hM₂ := asSinkWire?_eq_some ha2
            simp only [ha2] at h; cases h; subst hM₂
            exact ⟨hv, .ctxStep E .sinkAppR⟩
          | none =>
            simp only [ha2] at h
            cases hs2 : stepCtrlTerm? c v M₂ with
            | some res2 =>
              rcases res2 with ⟨v2, R2⟩
              simp only [hs2] at h; cases h
              have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.appR A (.gate k cir)) .hole))
                (hperm.trans (by simp)) hv hs2
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            | none => simp only [hs2] at h; cases h
      | var _ | wire _ | unit =>
        simp only at h
        cases ha2 : asSinkWire? M₂ with
        | some s2 =>
          rcases s2 with ⟨ζ, q, R⟩
          have hM₂ := asSinkWire?_eq_some ha2
          simp only [ha2] at h; cases h; subst hM₂
          exact ⟨hv, .ctxStep E .sinkAppR⟩
        | none =>
          simp only [ha2] at h
          cases hs2 : stepCtrlTerm? c v M₂ with
          | some res2 =>
            rcases res2 with ⟨v2, R2⟩
            simp only [hs2] at h; cases h
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using
              stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.appR A _) .hole))
                (hperm.trans (by simp)) hv hs2
          | none => simp only [hs2] at h; cases h
      | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.appL A M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases ha2 : asSinkWire? M₂ with
          | some s2 =>
            rcases s2 with ⟨ζ, q, R⟩
            have hM₂ := asSinkWire?_eq_some ha2
            simp only [ha2] at h; cases h; subst hM₂
            exact ⟨hv, .ctxStep E .sinkAppR⟩
          | none =>
            simp only [ha2] at h
            cases hs2 : stepCtrlTerm? c v M₂ with
            | some res2 =>
              rcases res2 with ⟨v2, R2⟩
              simp only [hs2] at h; cases h
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using
                stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.appR A _) .hole))
                  (hperm.trans (by simp)) hv hs2
            | none => simp only [hs2] at h; cases h
  | .letUnit M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkLetUnitL⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | unit => simp only at h; cases h; exact ⟨hv, .ctxStep E .letUnit⟩
      | var _ | wire _ | lam _ _ | gate _ _ =>
        simp only at h
        cases ha2 : asSinkWire? M₂ with
        | some s2 =>
          rcases s2 with ⟨ζ, q, R⟩
          have hM₂ := asSinkWire?_eq_some ha2
          simp only [ha2] at h; cases h; subst hM₂
          exact ⟨hv, .ctxStep E .sinkLetUnitR⟩
        | none =>
          simp only [ha2] at h
          cases hs2 : stepCtrlTerm? c v M₂ with
          | some res2 =>
            rcases res2 with ⟨v2, R2⟩
            simp only [hs2] at h; cases h
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using
              stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.letUnitR _) .hole))
                (hperm.trans (by simp)) hv hs2
          | none => simp only [hs2] at h; cases h
      | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.letUnitL M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases ha2 : asSinkWire? M₂ with
          | some s2 =>
            rcases s2 with ⟨ζ, q, R⟩
            have hM₂ := asSinkWire?_eq_some ha2
            simp only [ha2] at h; cases h; subst hM₂
            exact ⟨hv, .ctxStep E .sinkLetUnitR⟩
          | none =>
            simp only [ha2] at h
            cases hs2 : stepCtrlTerm? c v M₂ with
            | some res2 =>
              rcases res2 with ⟨v2, R2⟩
              simp only [hs2] at h; cases h
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using
                stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.letUnitR _) .hole))
                  (hperm.trans (by simp)) hv hs2
            | none => simp only [hs2] at h; cases h
  | .letPair A B M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkLetPair⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | pair V₁ V₂ =>
        simp only at h
        by_cases hval : (isCValBool V₁ && isCValBool V₂) = true
        · simp only [hval, ite_true] at h; cases h
          simp only [Bool.and_eq_true] at hval
          exact ⟨hv, .ctxStep E (.letPair (isCValBool_eq_true_iff.mp hval.1)
            (isCValBool_eq_true_iff.mp hval.2))⟩
        · simp only [hval, Bool.false_eq_true, ite_false] at h
          cases hs1 : stepCtrlTerm? c v (.pair V₁ V₂) with
          | some res1 =>
            rcases res1 with ⟨v1, R1⟩
            simp only [hs1] at h; cases h
            have ih := stepCtrlTerm?_sound_aux (.pair V₁ V₂) (E.comp (.ctx1 (.letPairL A B M₂) .hole))
              (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs1] at h; cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.letPairL A B M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .letSeq A B C₁ M₁ N₁ N₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkLetSeq⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | seq V₁ V₂ =>
        simp only at h
        by_cases hval : (isCValBool V₁ && isCValBool V₂) = true
        · simp only [hval, ite_true] at h; cases h
          simp only [Bool.and_eq_true] at hval
          exact ⟨hv, .ctxStep E (.letSeq (isCValBool_eq_true_iff.mp hval.1)
            (isCValBool_eq_true_iff.mp hval.2))⟩
        · simp only [hval, Bool.false_eq_true, ite_false] at h
          cases hs1 : stepCtrlTerm? c v (.seq V₁ V₂) with
          | some res1 =>
            rcases res1 with ⟨v1, R1⟩
            simp only [hs1] at h; cases h
            have ih := stepCtrlTerm?_sound_aux (.seq V₁ V₂) (E.comp (.ctx1 (.letSeqL A B C₁ N₁ N₂) .hole))
              (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs1] at h; cases h
      | qif C_q B₁ B₀ =>
        cases C_q with
        | wire q =>
          cases N₁ with
          | var idx =>
            cases idx with
            | zero =>
              simp only at h
              cases hs1 : stepCtrlTerm? c v (.qif (.wire q) B₁ B₀) with
              | some res1 =>
                rcases res1 with ⟨v1, R1⟩
                simp only [hs1] at h; cases h
                have ih := stepCtrlTerm?_sound_aux (.qif (.wire q) B₁ B₀)
                  (E.comp (.ctx1 (.letSeqL A B C₁ (.var 0) N₂) .hole))
                  (hperm.trans (by simp)) hv hs1
                simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
              | none => simp only [hs1] at h; cases h
            | succ k =>
              simp only at h; cases h
              exact ⟨hv, .ctxStep E (.letSeqQif (by intro hc; cases hc))⟩
          | wire _ | unit | lam _ _ | gate _ _ =>
            simp only at h; cases h
            exact ⟨hv, .ctxStep E (.letSeqQif (by intro hc; cases hc))⟩
          | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _
          | letSeq _ _ _ _ _ _ | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
            simp only at h; cases h
            exact ⟨hv, .ctxStep E (.letSeqQif (by intro hc; cases hc))⟩
        | var _ | unit | lam _ _ | gate _ _
        | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _
        | letSeq _ _ _ _ _ _ | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
          simp only at h
          split at h
          · rename_i v1 R1 hs1
            cases h
            have ih := stepCtrlTerm?_sound_aux (.qif _ B₁ B₀)
              (E.comp (.ctx1 (.letSeqL A B C₁ N₁ N₂) .hole))
              (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          · cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.letSeqL A B C₁ N₁ N₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .await M₁, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkAwait⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | seq V₁ V₂ =>
        simp only at h
        by_cases hval : (isCValBool V₁ && isCValBool V₂) = true
        · simp only [hval, ite_true] at h; cases h
          simp only [Bool.and_eq_true] at hval
          exact ⟨hv, .ctxStep E (.awaitSeq (isCValBool_eq_true_iff.mp hval.1)
            (isCValBool_eq_true_iff.mp hval.2))⟩
        · simp only [hval, Bool.false_eq_true, ite_false] at h
          cases hs1 : stepCtrlTerm? c v (.seq V₁ V₂) with
          | some res1 =>
            rcases res1 with ⟨v1, R1⟩
            simp only [hs1] at h; cases h
            have ih := stepCtrlTerm?_sound_aux (.seq V₁ V₂) (E.comp (.ctx1 .await .hole))
              (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs1] at h; cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 .await .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .assocL M₁, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkAssocL⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | seq M11 V₃ =>
        cases M11 with
        | seq V₁ V₂ =>
          simp only at h
          by_cases hval : (isCValBool V₁ && isCValBool V₂ && isCValBool V₃) = true
          · simp only [hval, ite_true] at h; cases h
            simp only [Bool.and_eq_true] at hval
            exact ⟨hv, .ctxStep E (.assocL (isCValBool_eq_true_iff.mp hval.1.1)
              (isCValBool_eq_true_iff.mp hval.1.2) (isCValBool_eq_true_iff.mp hval.2))⟩
          · simp only [hval, Bool.false_eq_true, ite_false] at h
            cases hs1 : stepCtrlTerm? c v (.seq (.seq V₁ V₂) V₃) with
            | some res1 =>
              rcases res1 with ⟨v1, R1⟩
              simp only [hs1] at h; cases h
              have ih := stepCtrlTerm?_sound_aux (.seq (.seq V₁ V₂) V₃)
                (E.comp (.ctx1 .assocL .hole)) (hperm.trans (by simp)) hv hs1
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            | none => simp only [hs1] at h; cases h
        | var _ | wire _ | unit | lam _ _ | gate _ _
        | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
        | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
          simp only at h
          split at h
          · rename_i v1 R1 hs1
            cases h
            have ih := stepCtrlTerm?_sound_aux (.seq _ V₃)
              (E.comp (.ctx1 .assocL .hole)) (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          · cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 .assocL .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .assocR M₁, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkAssocR⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | seq V₁ M12 =>
        cases M12 with
        | seq V₂ V₃ =>
          simp only at h
          by_cases hval : (isCValBool V₁ && isCValBool V₂ && isCValBool V₃) = true
          · simp only [hval, ite_true] at h; cases h
            simp only [Bool.and_eq_true] at hval
            exact ⟨hv, .ctxStep E (.assocR (isCValBool_eq_true_iff.mp hval.1.1)
              (isCValBool_eq_true_iff.mp hval.1.2) (isCValBool_eq_true_iff.mp hval.2))⟩
          · simp only [hval, Bool.false_eq_true, ite_false] at h
            cases hs1 : stepCtrlTerm? c v (.seq V₁ (.seq V₂ V₃)) with
            | some res1 =>
              rcases res1 with ⟨v1, R1⟩
              simp only [hs1] at h; cases h
              have ih := stepCtrlTerm?_sound_aux (.seq V₁ (.seq V₂ V₃))
                (E.comp (.ctx1 .assocR .hole)) (hperm.trans (by simp)) hv hs1
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            | none => simp only [hs1] at h; cases h
        | var _ | wire _ | unit | lam _ _ | gate _ _
        | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
        | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
          simp only at h
          split at h
          · rename_i v1 R1 hs1
            cases h
            have ih := stepCtrlTerm?_sound_aux (.seq V₁ _)
              (E.comp (.ctx1 .assocR .hole)) (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          · cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 .assocR .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .interch M₁, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkInterch⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | pair P₁ P₂ =>
        cases P₁ with
        | seq V₁ V₂ =>
          cases P₂ with
          | seq V₃ V₄ =>
            simp only at h
            by_cases hval : (isCValBool V₁ && isCValBool V₂ && isCValBool V₃ && isCValBool V₄) = true
            · simp only [hval, ite_true] at h; cases h
              simp only [Bool.and_eq_true] at hval
              exact ⟨hv, .ctxStep E (.interch
                (isCValBool_eq_true_iff.mp hval.1.1.1) (isCValBool_eq_true_iff.mp hval.1.1.2)
                (isCValBool_eq_true_iff.mp hval.1.2) (isCValBool_eq_true_iff.mp hval.2))⟩
            · simp only [hval, Bool.false_eq_true, ite_false] at h
              cases hs1 : stepCtrlTerm? c v (.pair (.seq V₁ V₂) (.seq V₃ V₄)) with
              | some res1 =>
                rcases res1 with ⟨v1, R1⟩
                simp only [hs1] at h; cases h
                have ih := stepCtrlTerm?_sound_aux (.pair (.seq V₁ V₂) (.seq V₃ V₄))
                  (E.comp (.ctx1 .interch .hole)) (hperm.trans (by simp)) hv hs1
                simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
              | none => simp only [hs1] at h; cases h
          | var _ | wire _ | unit | lam _ _ | gate _ _
          | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
          | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
            simp only at h
            split at h
            · rename_i v1 R1 hs1
              cases h
              have ih := stepCtrlTerm?_sound_aux (.pair (.seq V₁ V₂) _)
                (E.comp (.ctx1 .interch .hole)) (hperm.trans (by simp)) hv hs1
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            · cases h
        | var _ | wire _ | unit | lam _ _ | gate _ _
        | pair _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
        | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
          simp only at h
          split at h
          · rename_i v1 R1 hs1
            cases h
            have ih := stepCtrlTerm?_sound_aux (.pair _ P₂)
              (E.comp (.ctx1 .interch .hole)) (hperm.trans (by simp)) hv hs1
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          · cases h
      | var _ | wire _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 .interch .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .qif C M₁ M₀, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? C with
    | some s1 =>
      rcases s1 with ⟨ζ, q, R⟩
      have hC := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hC
      exact ⟨hv, .ctxStep E .sinkQifCond⟩
    | none =>
      simp only [ha1] at h
      cases C with
      | wire q =>
        simp only at h
        cases hs1 : stepCtrlTerm? ((q, true) :: c) v M₁ with
        | some res1 =>
          rcases res1 with ⟨v1, R1⟩
          simp only [hs1] at h; cases h
          have hperm' : List.Perm ((q, true) :: c) (c_out ++ [(q, true)]) :=
            (hperm.cons (q, true)).trans (List.perm_append_comm (l₁ := [(q, true)]) (l₂ := c_out))
          have ih := stepCtrlTerm?_sound_aux M₁ (E.comp (.qifThen q .hole M₀)) hperm' hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug] using ih
        | none =>
          simp only [hs1] at h
          cases hs0 : stepCtrlTerm? ((q, false) :: c) v M₀ with
          | some res0 =>
            rcases res0 with ⟨v0, R0⟩
            simp only [hs0] at h; cases h
            have hperm' : List.Perm ((q, false) :: c) (c_out ++ [(q, false)]) :=
              (hperm.cons (q, false)).trans (List.perm_append_comm (l₁ := [(q, false)]) (l₂ := c_out))
            have ih := stepCtrlTerm?_sound_aux M₀ (E.comp (.qifElse q M₁ .hole)) hperm' hv hs0
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug] using ih
          | none =>
            simp only [hs0] at h
            cases hr : readyQifMerge? q M₁ M₀ with
            | none => simp only [hr] at h; cases h
            | some resm =>
              rcases resm with ⟨s₀, ws₀, ws₁, V₀⟩
              simp only [hr] at h
              by_cases hcd : ctrlDisjointBool c ws₀ = true
              · simp only [hcd, ite_true] at h; cases h
                have hready_c := hr
                simp only [readyQifMerge?] at hr
                split at hr
                · split at hr
                  · split at hr
                    · rename_i b₁ b₀ _ _ hchecks
                      simp only [Option.some.injEq, Prod.mk.injEq] at hr
                      obtain ⟨hs0_eq, hws0_eq, hws1_eq, _⟩ := hr
                      simp only [Bool.and_eq_true, Bool.not_eq_true'] at hchecks
                      have hnd_ws : List.Nodup ws₀ := by
                        rw [← hws0_eq]; exact nodupWires_eq_true_iff.mp hchecks.1.1
                      have hperm_ws : List.Perm ws₀ ws₁ := by
                        rw [← hws0_eq, ← hws1_eq]; exact isPermBool_perm hchecks.1.2
                      have hlen : ws₁.length = ws₀.length := hperm_ws.length_eq.symm
                      have hq_not : q ∉ ws₀ := by
                        rw [← hws0_eq]; simpa [List.contains_eq_mem] using hchecks.2
                      have hdisj_c : ∀ qb ∈ c, qb.1 ∉ ws₀ := ctrlDisjointBool_eq_true_iff.mp hcd
                      have hdisj_out : ∀ qb ∈ c_out, qb.1 ∉ ws₀ := fun qb hmem =>
                        hdisj_c qb (hperm.mem_iff.mpr hmem)
                      have hdisj_qc : ∀ qb ∈ (q, true) :: c, qb.1 ∉ ws₀ := by
                        intro qb hqb
                        rcases List.mem_cons.mp hqb with rfl | hqb'
                        · exact hq_not
                        · exact hdisj_c qb hqb'
                      refine ⟨ValidSVec_applyCtrlPermSim ((q, true) :: c) ws₀ ws₁ hlen hv, ?_⟩
                      rw [Sim_toVec_applyCtrlPermSim ((q, true) :: c) ws₀ ws₁ hlen hdisj_qc hv,
                        ctrlMat_perm (hperm.cons (q, true))]
                      exact .ctxStep E (.ctrlPermMerge hready_c hlen hnd_ws hperm_ws hdisj_out)
                    · cases hr
                  · cases hr
                · cases hr
              · simp only [hcd, Bool.false_eq_true, ite_false] at h; cases h
      | var _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i vc Rc hsc
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.qifCond M₁ M₀) .hole))
            (hperm.trans (by simp)) hv hsc
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h
  | .sink ζ M₁ M₂, c, c_out, E, hperm, v, hv, v', M', h => by
    simp only [stepCtrlTerm?] at h
    cases ha1 : asSinkWire? M₁ with
    | some s1 =>
      rcases s1 with ⟨ζ₂, q₂, R⟩
      have hM₁ := asSinkWire?_eq_some ha1
      simp only [ha1] at h; cases h; subst hM₁
      exact ⟨hv, .ctxStep E .sinkSink⟩
    | none =>
      simp only [ha1] at h
      cases M₁ with
      | wire q₁ =>
        simp only at h
        cases ha2 : asSinkWire? M₂ with
        | some s2 =>
          rcases s2 with ⟨ζ₂, q₂, rest⟩
          have hM₂ := asSinkWire?_eq_some ha2
          simp only [ha2] at h
          by_cases hlt : ζ₂.val < ζ.val
          · simp only [hlt, ite_true] at h; cases h; subst hM₂
            exact ⟨hv, .ctxStep E (.sinkSwap hlt)⟩
          · simp only [hlt, ite_false] at h
            cases hs2 : stepCtrlTerm? c v M₂ with
            | some res2 =>
              rcases res2 with ⟨v2, R2⟩
              simp only [hs2] at h; cases h
              have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.sinkBody ζ q₁) .hole))
                (hperm.trans (by simp)) hv hs2
              simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
            | none => simp only [hs2] at h; cases h
        | none =>
          simp only [ha2] at h
          cases hs2 : stepCtrlTerm? c v M₂ with
          | some res2 =>
            rcases res2 with ⟨v2, R2⟩
            simp only [hs2] at h; cases h
            have ih := stepCtrlTerm?_sound_aux M₂ (E.comp (.ctx1 (.sinkBody ζ q₁) .hole))
              (hperm.trans (by simp)) hv hs2
            simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
          | none => simp only [hs2] at h; cases h
      | var _ | unit | lam _ _ | gate _ _ => simp only at h; cases h
      | pair _ _ | seq _ _ | app _ _ _ | letUnit _ _ | letPair _ _ _ _ | letSeq _ _ _ _ _ _
      | await _ | assocL _ | assocR _ | interch _ | qif _ _ _ | sink _ _ _ =>
        simp only at h
        split at h
        · rename_i v1 R1 hs1
          cases h
          have ih := stepCtrlTerm?_sound_aux _ (E.comp (.ctx1 (.sinkArg ζ M₂) .hole))
            (hperm.trans (by simp)) hv hs1
          simpa only [CtrlCtx.plug_comp, CtrlCtx.plug, UnaryFrame.plug] using ih
        · cases h

theorem stepCtrlTerm?_sound {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N S : Nat} {v : Sim.SVec K} (hv : ValidSVec N v) {M : CTerm N S}
    {v' : Sim.SVec K} {M' : CTerm N S}
    (hstep : stepCtrlTerm? ([] : List (Fin N × Bool)) v M = some (v', M')) :
    ValidSVec N v' ∧ CtrlStep K N S ⟨M, Sim.toVec (qs N) v⟩ ⟨M', Sim.toVec (qs N) v'⟩ :=
  stepCtrlTerm?_sound_aux M .hole (.refl _) hv hstep

theorem runCtrlTerm_star {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]
    {N S : Nat} : ∀ (fuel : Nat) {v : Sim.SVec K}, ValidSVec N v → (M : CTerm N S) →
    ValidSVec N (runCtrlTerm fuel v M).1 ∧
      CtrlStar K N S ⟨M, Sim.toVec (qs N) v⟩
        ⟨(runCtrlTerm fuel v M).2, Sim.toVec (qs N) (runCtrlTerm fuel v M).1⟩
  | 0, _, hv, M => ⟨hv, .refl _⟩
  | fuel + 1, v, hv, M => by
    unfold runCtrlTerm
    cases hs : stepCtrlTerm? ([] : List (Fin N × Bool)) v M with
    | none => exact ⟨hv, .refl _⟩
    | some res =>
      obtain ⟨hv1, hstep⟩ := stepCtrlTerm?_sound hv hs
      obtain ⟨hv_end, hstar⟩ := runCtrlTerm_star fuel hv1 res.2
      exact ⟨hv_end, .step hstep hstar⟩

/-- Bounded reduction of `switchCTerm` reaches an irreducible ground value form on all 4 basis inputs. -/
theorem switchOpSem_reaches_nf :
    (List.range 4).all (fun i =>
      let r := runCtrlTerm 300 [(switchInitIndex i, (1 : QOmega))] switchCTerm
      (stepCtrlTerm? ([] : List (Fin 8 × Bool)) r.1 r.2).isNone &&
        (extractCtrlColumn 8 6 r.1 r.2).isSome) = true := by
  decide +kernel

/-- The Choi matrix of the normal forms reached by `CtrlStar` from `switchCTerm` is
exactly `Examples.switchChoi`. -/
theorem switchOpSem_choi_eq :
    (switchOpSemColumns 300).map (Channel.choi 4) = some Examples.switchChoi := by
  decide +kernel

/-- The `P(+)` probability extracted from `switchCTerm` under `CtrlStar` is `3 / 4`. -/
theorem switchOpSem_plus_eq :
    (switchOpSemColumns 300).map Examples.plusProb = some (QOmega.ofRat (3 / 4)) := by
  decide +kernel

/-- The operational SWITCH Choi matrix agrees with both `compileQ` pipelines (`switchRaw` and `switchSimp`). -/
theorem switchOpSem_agrees_with_compileQ :
    (switchOpSemColumns 300).map (Channel.choi 4) = Examples.switchRaw.toOption.map (·.choi (K := QOmega)) ∧
    (switchOpSemColumns 300).map (Channel.choi 4) = Examples.switchSimp.toOption.map (·.choi (K := QOmega)) := by
  refine ⟨?_, ?_⟩
  · rw [switchOpSem_choi_eq, Examples.SwitchTest.raw_choi]
  · rw [switchOpSem_choi_eq, Examples.SwitchTest.simp_choi]

end SimBridgeAndSwitch

end Ctrl
end OpSem
end Qif
