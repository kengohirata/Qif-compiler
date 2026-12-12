import QifProof.Circuit.Semantics
import Qif.Sim

/-!
# The sparse simulator computes the matrix semantics

`Sim.run c adj L` (`Qif/Sim.lean`) acts on the middle block of every flat index
`n = (h · P + m) · L + l` (`m < P`, `l < L`).  We prove, by induction on the circuit, that it
applies exactly `Circuit.denote c` (or its adjoint when `adj`) to that block, for every outer
index `h` and inner index `l`:

* `Sim.run_spec`;
* `Sim.apply_eq_denote`: `toVec (apply c v) = denote c ⬝ toVec v` (the step-action equivalence);
* `Sim.apply_get`: the same, entrywise, with an arbitrary outer tag `h` (batched columns).

Hence every simulation result used in the compile-time tests (`decide +kernel`) is a statement
about `Circuit.denote`.
-/

namespace Qif

namespace Sim

open Mat

section
variable {K : Type} [Scalar K]

/-! ### Sparse vectors -/

theorem get_eq_lsum (v : SVec K) (n : Nat) :
    get v n = lsum v (fun e => if e.1 = n then e.2 else 0) := by
  induction v with
  | nil => rfl
  | cons e v ih =>
    show (if e.1 = n then e.2 + get v n else get v n) = _
    rw [lsum_cons, ← ih]
    split <;> simp

theorem get_nil (n : Nat) : get ([] : SVec K) n = 0 := rfl

theorem get_single (i n : Nat) (b : K) : get [(i, b)] n = if i = n then b else 0 := by
  show (if i = n then b + 0 else 0) = _
  split <;> simp

theorem get_append (v w : SVec K) (n : Nat) : get (v ++ w) n = get v n + get w n := by
  simp only [get_eq_lsum, lsum_append]

theorem get_map (v : SVec K) (F : Nat × K → Nat × K) (n : Nat) :
    get (v.map F) n = lsum v (fun e => if (F e).1 = n then (F e).2 else 0) := by
  simp only [get_eq_lsum, lsum_map]

theorem get_flatMap (v : SVec K) (F : Nat × K → SVec K) (n : Nat) :
    get (v.flatMap F) n = lsum v (fun e => get (F e) n) := by
  simp only [get_eq_lsum, lsum_flatMap]

theorem get_filter (v : SVec K) (p : Nat → Bool) (n : Nat) :
    get (v.filter fun e => p e.1) n = if p n then get v n else 0 := by
  have hl : ∀ w : SVec K, lsum (w.filter fun e => p e.1) (fun e => if e.1 = n then e.2 else 0) =
      lsum w (fun e => if p e.1 then (if e.1 = n then e.2 else 0) else 0) := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih =>
      rw [List.filter_cons]
      by_cases hp : p e.1 = true
      · simp only [hp, ite_true, lsum_cons, ih]
      · simp only [hp, Bool.false_eq_true, ite_false, lsum_cons, ih, K_zero_add]
  rw [get_eq_lsum, hl, get_eq_lsum]
  by_cases hpn : p n = true
  · simp only [hpn, ite_true]
    apply lsum_congr
    intro e _
    by_cases he : e.1 = n
    · simp [he, hpn]
    · simp [he]
  · simp only [hpn, Bool.false_eq_true, ite_false]
    rw [← lsum_zero (K := K) v]
    apply lsum_congr
    intro e _
    by_cases he : e.1 = n
    · simp [he, hpn]
    · simp [he]

theorem get_addEntry (e : Nat × K) (v : SVec K) (n : Nat) :
    get (addEntry e v) n = (if e.1 = n then e.2 else 0) + get v n := by
  induction v with
  | nil => simp [addEntry, get_eq_lsum]
  | cons f v ih =>
    simp only [addEntry]
    split
    · rename_i hfe
      simp only [get_eq_lsum, lsum_cons]
      rw [hfe]
      by_cases h : e.1 = n <;> simp [h] <;> grind
    · simp only [get_eq_lsum, lsum_cons] at ih ⊢
      rw [ih]; grind

theorem get_merge [DecidableEq K] (v : SVec K) (n : Nat) : get (merge v) n = get v n := by
  have h1 : ∀ w : SVec K, get (w.filter fun e => !decide (e.2 = 0)) n = get w n := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih =>
      rw [List.filter_cons]
      by_cases h0 : e.2 = 0
      · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false]
        rw [ih]
        show _ = if e.1 = n then e.2 + get w n else get w n
        simp [h0]
      · simp only [h0, decide_false, Bool.not_false, ite_true]
        show (if e.1 = n then e.2 + get _ n else get _ n) =
          (if e.1 = n then e.2 + get w n else get w n)
        rw [ih]
  have h2 : ∀ w : SVec K, get (w.foldr addEntry []) n = get w n := by
    intro w
    induction w with
    | nil => rfl
    | cons e w ih =>
      rw [List.foldr_cons, get_addEntry, ih]
      show _ = if e.1 = n then e.2 + get w n else get w n
      split <;> simp
  unfold merge
  rw [h1, h2]

theorem get_mergeIf [DecidableEq K] (b : Bool) (v : SVec K) (n : Nat) :
    get (mergeIf b v) n = get v n := by
  cases b
  · rfl
  · exact get_merge v n

/-! ### Index arithmetic: `n = (h · P + m) · L + l` -/

theorem enc_div {P L h m l : Nat} (hl : l < L) : ((h * P + m) * L + l) / L = h * P + m := by
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hL, Nat.div_eq_of_lt hl, Nat.zero_add]

theorem enc_mod {P L h m l : Nat} (hl : l < L) : ((h * P + m) * L + l) % L = l := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl]

theorem hm_div {P h m : Nat} (hm : m < P) : (h * P + m) / P = h := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hP, Nat.div_eq_of_lt hm, Nat.zero_add]

theorem hm_mod {P h m : Nat} (hm : m < P) : (h * P + m) % P = m := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm]

/-- Every index decomposes. -/
theorem enc_decomp (n P L : Nat) :
    n = (n / L / P * P + n / L % P) * L + n % L := by
  rw [Nat.mul_comm (n / L / P) P, Nat.div_add_mod (n / L) P, Nat.mul_comm, Nat.div_add_mod]

/-- The decomposition is unique. -/
theorem enc_inj {P L h m l h' m' l' : Nat} (hm : m < P) (hl : l < L) (hm' : m' < P)
    (hl' : l' < L) :
    (h * P + m) * L + l = (h' * P + m') * L + l' ↔ h = h' ∧ m = m' ∧ l = l' := by
  constructor
  · intro e
    have e1 := congrArg (· / L) e
    have e2 := congrArg (· % L) e
    simp only [enc_div hl, enc_div hl', enc_mod hl, enc_mod hl'] at e1 e2
    have e3 := congrArg (· / P) e1
    have e4 := congrArg (· % P) e1
    simp only [hm_div hm, hm_div hm', hm_mod hm, hm_mod hm'] at e3 e4
    exact ⟨e3, e4, e2⟩
  · rintro ⟨rfl, rfl, rfl⟩; rfl

/-- `n` is the index `(h, m, l)` iff its components are. -/
theorem eq_enc_iff {n P L h m l : Nat} (hm : m < P) (hl : l < L) :
    n = (h * P + m) * L + l ↔ n / L / P = h ∧ n / L % P = m ∧ n % L = l := by
  have hP : 0 < P := Nat.lt_of_le_of_lt (Nat.zero_le _) hm
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  conv => lhs; lhs; rw [enc_decomp n P L]
  exact enc_inj (Nat.mod_lt _ hP) (Nat.mod_lt _ hL) hm hl

/-- Replacing the middle digit. -/
theorem enc_replace (n P L m' : Nat) :
    n - n / L % P * L + m' * L = (n / L / P * P + m') * L + n % L := by
  have e := enc_decomp n P L
  generalize n / L / P = q at e ⊢
  generalize n / L % P = m at e ⊢
  generalize n % L = l at e ⊢
  subst e
  simp only [Nat.add_mul]
  generalize q * P * L = A
  generalize m * L = B
  generalize m' * L = C
  omega

end

/-! ### Gates -/

theorem unflat_eq_iff {xs : Ports} {m : Nat} (hm : m < xs.prod) (y : Basis xs) :
    Basis.unflat xs ⟨m, hm⟩ = y ↔ m = Basis.flat y := by
  constructor
  · rintro rfl; exact (Basis.flat_unflat xs ⟨m, hm⟩).symm
  · rintro rfl; exact Basis.unflat_toFin y

section
variable {K : Type} [Scalar K] [CliffordT K]

open CliffordT

omit [CliffordT K] in
/-- Permutation gates: the image index is the flat index of the permuted basis state. -/
theorem perm_spec {xs : Ports} (σ : Basis xs → Basis xs) (π : Nat → Nat) (m : Nat)
    (hm : m < xs.prod) (hπ : Basis.flat (σ (Basis.unflat xs ⟨m, hm⟩)) = π m) (a : K)
    (y : Basis xs) :
    get [(π m, a)] (Basis.flat y) = (Mat.ofFun σ : Mat K xs xs) y (Basis.unflat xs ⟨m, hm⟩) * a := by
  rw [get_single]
  show _ = (if σ (Basis.unflat xs ⟨m, hm⟩) = y then 1 else 0) * a
  have : σ (Basis.unflat xs ⟨m, hm⟩) = y ↔ π m = Basis.flat y := by
    rw [← hπ]
    exact ⟨fun h => h ▸ rfl, fun h => Basis.toFin_injective (Fin.ext h)⟩
  by_cases h : π m = Basis.flat y
  · simp [h, this.mpr h]
  · have h' : ¬ σ (Basis.unflat xs ⟨m, hm⟩) = y := fun e => h (this.mp e)
    simp [h, h']

/-- **Gate step**: the simulator's image of a basis state is the gate's column. -/
theorem gateAct_spec (g : Gate) (m : Nat) (hm : m < g.ports.prod) (a : K) (b : Basis g.ports) :
    get (gateAct g m a) (Basis.flat b) = (g.mat : Mat K _ _) b (Basis.unflat g.ports ⟨m, hm⟩) * a := by
  cases g with
  | x | y | z | h | s | sdg | t | tdg =>
    obtain ⟨i, ⟨⟩⟩ := b
    have hm' : m = 0 ∨ m = 1 := by simp at hm; omega
    rcases hm' with rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
      simp [gateAct, get, Gate.mat, Mat.m2, Basis.flat, Basis.unflat]
  | cx =>
    refine perm_spec cxPerm (fun j => 2 * (j / 2) + (j % 2 + j / 2) % 2) m hm ?_ a b
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simp at hm; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [cxPerm, Basis.unflat, Basis.flat, Fin.add_def]
  | swap =>
    refine perm_spec swapPerm (fun j => 2 * (j % 2) + j / 2) m hm ?_ a b
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simp at hm; omega
    rcases this with rfl | rfl | rfl | rfl <;> simp [swapPerm, Basis.unflat, Basis.flat]
  | ccx =>
    refine perm_spec ccxPerm
      (fun j => 4 * (j / 4) + 2 * (j / 2 % 2) + (j % 2 + j / 4 * (j / 2 % 2)) % 2) m hm ?_ a b
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 ∨ m = 4 ∨ m = 5 ∨ m = 6 ∨ m = 7 := by
      simp at hm; omega
    rcases this with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [ccxPerm, Basis.unflat, Basis.flat, Fin.add_def]
  | xd d k =>
    refine perm_spec (shiftPerm k) (fun j => (j + k.val) % d) m hm ?_ a b
    simp [shiftPerm, Basis.flat, Basis.unflat, Fin.val_add]
  | cz =>
    obtain ⟨i, j, ⟨⟩⟩ := b
    have : m = 0 ∨ m = 1 ∨ m = 2 ∨ m = 3 := by simp at hm; omega
    rcases this with rfl | rfl | rfl | rfl <;> rcases fin2_cases i with rfl | rfl <;>
      rcases fin2_cases j with rfl | rfl <;>
      simp [gateAct, get, Gate.mat, Mat.diag, Mat.monomial, czPhase, Basis.flat, Basis.unflat]

/-- The adjoint gate implements the conjugate transpose (via `Gate.mat_adj`). -/
theorem gateAct_adj_spec (g : Gate) (m : Nat) (hm : m < g.ports.prod) (a : K)
    (b : Basis g.ports) :
    get (gateAct g.adj m a) (Basis.flat b) =
      star ((g.mat : Mat K _ _) (Basis.unflat g.ports ⟨m, hm⟩) b) * a := by
  have hadj := congrFun (congrFun (Gate.mat_adj (K := K) g) b) (Basis.unflat g.ports ⟨m, hm⟩)
  cases g with
  | x => exact (gateAct_spec Gate.x.adj m hm a b).trans (congrArg (· * a) hadj)
  | y => exact (gateAct_spec Gate.y.adj m hm a b).trans (congrArg (· * a) hadj)
  | z => exact (gateAct_spec Gate.z.adj m hm a b).trans (congrArg (· * a) hadj)
  | h => exact (gateAct_spec Gate.h.adj m hm a b).trans (congrArg (· * a) hadj)
  | s => exact (gateAct_spec Gate.s.adj m hm a b).trans (congrArg (· * a) hadj)
  | sdg => exact (gateAct_spec Gate.sdg.adj m hm a b).trans (congrArg (· * a) hadj)
  | t => exact (gateAct_spec Gate.t.adj m hm a b).trans (congrArg (· * a) hadj)
  | tdg => exact (gateAct_spec Gate.tdg.adj m hm a b).trans (congrArg (· * a) hadj)
  | cx => exact (gateAct_spec Gate.cx.adj m hm a b).trans (congrArg (· * a) hadj)
  | cz => exact (gateAct_spec Gate.cz.adj m hm a b).trans (congrArg (· * a) hadj)
  | swap => exact (gateAct_spec Gate.swap.adj m hm a b).trans (congrArg (· * a) hadj)
  | ccx => exact (gateAct_spec Gate.ccx.adj m hm a b).trans (congrArg (· * a) hadj)
  | xd d k => exact (gateAct_spec (Gate.xd d k).adj m hm a b).trans (congrArg (· * a) hadj)

/-- Images of basis states stay in range. -/
theorem gateAct_lt (g : Gate) (m : Nat) (hm : m < g.ports.prod) (a : K) :
    ∀ f ∈ gateAct g m a, f.1 < g.ports.prod := by
  intro f hf
  cases g with
  | x | y | z | h | s | sdg | t | tdg =>
    simp only [gateAct] at hf
    split at hf <;> simp at hf <;> rcases hf with rfl | rfl <;> simp
  | cx | swap | cz =>
    simp only [gateAct, List.mem_singleton] at hf
    subst hf; simp at hm ⊢; omega
  | ccx =>
    simp only [gateAct, List.mem_singleton] at hf
    subst hf; simp at hm ⊢
    have := Nat.mod_lt (m % 2 + m / 4 * (m / 2 % 2)) (show 0 < 2 by decide)
    omega
  | xd d k =>
    simp only [gateAct, List.mem_singleton] at hf
    subst hf; simp
    exact Nat.mod_lt _ k.pos

theorem gateAct_adj_lt (g : Gate) (m : Nat) (hm : m < g.ports.prod) (a : K) :
    ∀ f ∈ gateAct g.adj m a, f.1 < g.ports.prod := by
  have := gateAct_lt g.adj m (by rw [Gate.ports_adj]; exact hm) a
  rwa [Gate.ports_adj] at this

end

/-! ### Flat indices of concatenations -/

theorem flat_append : {xs ys : Ports} → (a : Basis xs) → (b : Basis ys) →
    Basis.flat (Basis.append a b) = Basis.flat a * ys.prod + Basis.flat b
  | [], _, (), b => by simp [Basis.flat]
  | d :: ds, ys, (i, a), b => by
    show (ds ++ ys).prod * i.val + Basis.flat (Basis.append a b) = _
    rw [flat_append a b, List.prod_append]
    simp only [Basis.flat]
    grind

/-! ### Implementing a matrix on the middle block -/

section
variable {K : Type} [Scalar K]

/-- `f` applies `M` to the middle block of every flat index, at every stride `L`, for every
outer index `h` and inner index `l`. -/
def Implements (f : Nat → SVec K → SVec K) (xs ys : Ports) (M : Mat K xs ys) : Prop :=
  ∀ (L h l : Nat) (v : SVec K) (y : Basis ys), l < L →
    get (f L v) ((h * ys.prod + Basis.flat y) * L + l) =
      bsum xs (fun x => M y x * get v ((h * xs.prod + Basis.flat x) * L + l))

/-- Relabellings that keep the flat index (identity, `regroup`) are free. -/
theorem impl_relabel {xs ys : Ports} (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hστ : ∀ x y, σ x = y ↔ x = τ y) (hflat : ∀ y, Basis.flat (τ y) = Basis.flat y)
    (hP : xs.prod = ys.prod) : Implements (fun _ v => v) xs ys (Mat.ofFun σ : Mat K xs ys) := by
  intro L h l v y _
  have : (fun x => (Mat.ofFun σ : Mat K xs ys) y x * get v ((h * xs.prod + Basis.flat x) * L + l)) =
      (fun x => if x = τ y then get v ((h * xs.prod + Basis.flat x) * L + l) else 0) := by
    funext x
    show (if σ x = y then (1 : K) else 0) * _ = _
    by_cases hx : x = τ y
    · simp [hx, (hστ (τ y) y).mpr rfl]
    · have : ¬ σ x = y := fun e => hx ((hστ x y).mp e)
      simp [hx, this]
  simp only
  rw [this, bsum_ite_eq, hflat, hP]

theorem impl_comp {xs ys zs : Ports} {f₁ f₂ : Nat → SVec K → SVec K} {M₁ : Mat K xs ys}
    {M₂ : Mat K ys zs} (h₁ : Implements f₁ xs ys M₁) (h₂ : Implements f₂ ys zs M₂) :
    Implements (fun L v => f₂ L (f₁ L v)) xs zs (M₂ ⬝ M₁) := by
  intro L h l v z hl
  simp only [h₂ L h l _ z hl, h₁ L h l v _ hl, Mat.mul_apply, bsum_mul_left, bsum_mul_right]
  rw [bsum_comm]
  apply bsum_congr; intro x; apply bsum_congr; intro y
  exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm

theorem impl_par {xs ys us vs : Ports} {f₁ f₂ : Nat → SVec K → SVec K} {M₁ : Mat K xs ys}
    {M₂ : Mat K us vs} (h₁ : Implements f₁ xs ys M₁) (h₂ : Implements f₂ us vs M₂) :
    Implements (fun L v => f₁ (L * vs.prod) (f₂ L v)) (xs ++ us) (ys ++ vs) (M₁ ⊗ₖ M₂) := by
  intro L h l v y hl
  obtain ⟨y₁, y₂, rfl⟩ : ∃ y₁ y₂, y = Basis.append y₁ y₂ := ⟨_, _, (Basis.append_split y).symm⟩
  have hy₂ := Basis.flat_lt y₂
  have e1 : (h * (ys ++ vs).prod + Basis.flat (Basis.append y₁ y₂)) * L + l =
      (h * ys.prod + Basis.flat y₁) * (L * vs.prod) + (Basis.flat y₂ * L + l) := by
    rw [flat_append, List.prod_append]
    grind
  have hl' : Basis.flat y₂ * L + l < L * vs.prod := by
    have : (Basis.flat y₂ + 1) * L ≤ vs.prod * L := Nat.mul_le_mul_right _ hy₂
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm vs.prod] at this
    omega
  simp only
  rw [e1, h₁ (L * vs.prod) h (Basis.flat y₂ * L + l) _ y₁ hl', bsum_append]
  apply bsum_congr; intro x₁
  have e2 : (h * xs.prod + Basis.flat x₁) * (L * vs.prod) + (Basis.flat y₂ * L + l) =
      ((h * xs.prod + Basis.flat x₁) * vs.prod + Basis.flat y₂) * L + l := by
    grind
  rw [e2, h₂ L _ l v y₂ hl, bsum_mul_left]
  apply bsum_congr; intro x₂
  rw [Mat.kron_apply_append, flat_append, List.prod_append]
  have e3 : ((h * xs.prod + Basis.flat x₁) * us.prod + Basis.flat x₂) * L + l =
      (h * (xs.prod * us.prod) + (Basis.flat x₁ * us.prod + Basis.flat x₂)) * L + l := by
    grind
  rw [e3]
  exact (Lean.Grind.Semiring.mul_assoc _ _ _).symm

theorem impl_mux {xs ys : Ports} {f₀ f₁ : Nat → SVec K → SVec K} {A B : Mat K xs ys}
    (h₀ : Implements f₀ xs ys A) (h₁ : Implements f₁ xs ys B) :
    Implements (fun L v => f₀ (2 * L) (v.filter fun e => e.1 / L % 2 == 0) ++
      f₁ (2 * L) (v.filter fun e => e.1 / L % 2 != 0)) (xs ++ [2]) (ys ++ [2]) (Mat.mux A B) := by
  intro L h l v y hl
  obtain ⟨y', c, rfl⟩ : ∃ (y' : Basis ys) (c : Basis [2]), y = Basis.append y' c :=
    ⟨_, _, (Basis.append_split y).symm⟩
  obtain ⟨cb, ⟨⟩⟩ := c
  have hcb := cb.isLt
  have enc2 : ∀ (zs : Ports) (z : Basis zs),
      (h * (zs ++ [2]).prod + Basis.flat (Basis.append (ys := [2]) z (cb, ()))) * L + l =
        (h * zs.prod + Basis.flat z) * (2 * L) + (cb.val * L + l) := by
    intro zs z
    rw [flat_append, List.prod_append]
    simp only [Basis.flat, List.prod_cons, List.prod_nil]
    grind
  have hl' : cb.val * L + l < 2 * L := by
    rcases fin2_cases cb with rfl | rfl <;> simp <;> omega
  have hdig : ∀ (zs : Ports) (z : Basis zs),
      ((h * zs.prod + Basis.flat z) * (2 * L) + (cb.val * L + l)) / L % 2 = cb.val := by
    intro zs z
    have : (h * zs.prod + Basis.flat z) * (2 * L) + (cb.val * L + l) =
        (((h * zs.prod + Basis.flat z)) * 2 + cb.val) * L + l := by grind
    rw [this, enc_div hl, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hcb]
  dsimp only
  rw [get_append, enc2, h₀ _ _ _ _ _ hl', h₁ _ _ _ _ _ hl']
  have hf0 : ∀ n, get (v.filter fun e => e.1 / L % 2 == 0) n =
      if (n / L % 2 == 0) = true then get v n else 0 := fun n =>
    get_filter v (fun n => n / L % 2 == 0) n
  have hf1 : ∀ n, get (v.filter fun e => e.1 / L % 2 != 0) n =
      if (n / L % 2 != 0) = true then get v n else 0 := fun n =>
    get_filter v (fun n => n / L % 2 != 0) n
  simp only [hf0, hf1, hdig]
  rw [bsum_append]
  have hR : ∀ x' : Basis xs,
      bsum [2] (fun c => Mat.mux A B (Basis.append (ys := [2]) y' (cb, ())) (Basis.append x' c) *
        get v ((h * (xs ++ [2]).prod + Basis.flat (Basis.append x' c)) * L + l)) =
      (if cb = 0 then A y' x' else B y' x') *
        get v ((h * xs.prod + Basis.flat x') * (2 * L) + (cb.val * L + l)) := by
    intro x'
    rw [bsum_single]
    have hi : ∀ i : Fin 2,
        Mat.mux A B (Basis.append (ys := [2]) y' (cb, ())) (Basis.append (ys := [2]) x' (i, ())) *
          get v ((h * (xs ++ [2]).prod + Basis.flat (Basis.append (ys := [2]) x' (i, ()))) * L + l) =
        if cb = i then (if i = 0 then A y' x' else B y' x') *
          get v ((h * (xs ++ [2]).prod + Basis.flat (Basis.append (ys := [2]) x' (i, ()))) * L + l)
        else 0 := by
      intro i; rw [Mat.mux_apply]; split <;> simp
    rw [fsum_congr hi, fsum_ite_eq', enc2]
  simp only [hR]
  rcases fin2_cases cb with rfl | rfl <;> simp

end

section
variable {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]

/-- The gate step implements the matrix `M` whose columns `gateAct` lists. -/
theorem impl_gateAct {b : Bool} (g' : Gate) (xs : Ports) (M : Mat K xs xs)
    (hM : ∀ m (hm : m < xs.prod) (a : K) (b : Basis xs),
      get (gateAct g' m a) (Basis.flat b) = M b (Basis.unflat xs ⟨m, hm⟩) * a)
    (hlt : ∀ m, m < xs.prod → ∀ (a : K), ∀ f ∈ gateAct g' m a, f.1 < xs.prod) :
    Implements (fun L v => mergeIf b (v.flatMap fun e =>
      (gateAct g' (e.1 / L % xs.prod) e.2).map fun f =>
        (e.1 - e.1 / L % xs.prod * L + f.1 * L, f.2))) xs xs M := by
  intro L h l v b hl
  have hP : 0 < xs.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) (Basis.flat_lt b)
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  dsimp only
  rw [get_mergeIf, get_flatMap]
  have hR : bsum xs (fun x => M b x * get v ((h * xs.prod + Basis.flat x) * L + l)) =
      lsum v (fun e => bsum xs (fun x =>
        M b x * (if e.1 = (h * xs.prod + Basis.flat x) * L + l then e.2 else 0))) := by
    simp only [get_eq_lsum v, lsum_mul_left]
    exact lsum_comm _ _ _
  rw [hR]
  apply lsum_congr
  intro e _
  have hm : e.1 / L % xs.prod < xs.prod := Nat.mod_lt _ hP
  have hl' : e.1 % L < L := Nat.mod_lt _ hL
  -- the right-hand side picks the basis state of the middle digit
  have hRe : bsum xs (fun x =>
      M b x * (if e.1 = (h * xs.prod + Basis.flat x) * L + l then e.2 else 0)) =
      if e.1 / L / xs.prod = h ∧ e.1 % L = l then
        M b (Basis.unflat xs ⟨e.1 / L % xs.prod, hm⟩) * e.2 else 0 := by
    have hx : ∀ x : Basis xs,
        M b x * (if e.1 = (h * xs.prod + Basis.flat x) * L + l then e.2 else 0) =
        if x = Basis.unflat xs ⟨e.1 / L % xs.prod, hm⟩ then
          (if e.1 / L / xs.prod = h ∧ e.1 % L = l then M b x * e.2 else 0) else 0 := by
      intro x
      have key := eq_enc_iff (n := e.1) (h := h) (Basis.flat_lt x) hl
      have hu := unflat_eq_iff hm x
      by_cases h1 : x = Basis.unflat xs ⟨e.1 / L % xs.prod, hm⟩
      · have h2 : e.1 / L % xs.prod = Basis.flat x := hu.mp h1.symm
        by_cases h3 : e.1 / L / xs.prod = h ∧ e.1 % L = l
        · rw [ite_eq_left (key.mpr ⟨h3.1, h2, h3.2⟩), ite_eq_left h1, ite_eq_left h3]
        · rw [ite_eq_right (fun hh => h3 ⟨(key.mp hh).1, (key.mp hh).2.2⟩), ite_eq_left h1, ite_eq_right h3,
            K_mul_zero]
      · rw [ite_eq_right (fun hh => h1 (hu.mpr (key.mp hh).2.1).symm), ite_eq_right h1, K_mul_zero]
    rw [bsum_congr hx, bsum_ite_eq]
  rw [hRe, get_map]
  -- the left-hand side: images of the gate column, placed back at the same `(q, l')`
  have hLe : ∀ f ∈ gateAct g' (e.1 / L % xs.prod) e.2,
      (if e.1 - e.1 / L % xs.prod * L + f.1 * L = (h * xs.prod + Basis.flat b) * L + l then f.2
        else 0) =
      if e.1 / L / xs.prod = h ∧ e.1 % L = l then (if f.1 = Basis.flat b then f.2 else 0)
        else 0 := by
    intro f hf
    have hf' := hlt _ hm e.2 f hf
    rw [enc_replace]
    have key := enc_inj (h := e.1 / L / xs.prod) (h' := h) hf' hl' (Basis.flat_lt b) hl
    by_cases h3 : e.1 / L / xs.prod = h ∧ e.1 % L = l
    · by_cases h5 : f.1 = Basis.flat b
      · rw [ite_eq_left (key.mpr ⟨h3.1, h5, h3.2⟩), ite_eq_left h3, ite_eq_left h5]
      · rw [ite_eq_right (fun hh => h5 (key.mp hh).2.1), ite_eq_left h3, ite_eq_right h5]
    · rw [ite_eq_right (fun hh => h3 ⟨(key.mp hh).1, (key.mp hh).2.2⟩), ite_eq_right h3]
  rw [lsum_congr hLe]
  by_cases h3 : e.1 / L / xs.prod = h ∧ e.1 % L = l
  · simp only [h3, and_self, ite_true]
    rw [← get_eq_lsum, hM _ hm]
  · simp only [h3, ite_false, lsum_zero]

end

/-! ### Block swaps -/

theorem swap_lt {X Y m : Nat} (hY : 0 < Y) (hm : m < X * Y) : m % Y * X + m / Y < X * Y := by
  have h1 : m / Y < X := (Nat.div_lt_iff_lt_mul hY).mpr hm
  have h2 : m % Y + 1 ≤ Y := Nat.mod_lt _ hY
  have h3 : (m % Y + 1) * X ≤ Y * X := Nat.mul_le_mul_right _ h2
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm Y X] at h3
  omega

theorem swap_iff {X Y m a b : Nat} (hm : m < X * Y) (ha : a < X) (hb : b < Y) :
    m % Y * X + m / Y = b * X + a ↔ m = a * Y + b := by
  have hY : 0 < Y := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
  have h1 : m / Y < X := (Nat.div_lt_iff_lt_mul hY).mpr hm
  constructor
  · intro e
    have e1 := congrArg (· % X) e
    have e2 := congrArg (· / X) e
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt h1, Nat.add_comm,
      Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha] at e1
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha),
      Nat.div_eq_of_lt h1, Nat.zero_add, Nat.add_comm,
      Nat.add_mul_div_right _ _ (Nat.lt_of_le_of_lt (Nat.zero_le _) ha), Nat.div_eq_of_lt ha,
      Nat.zero_add] at e2
    rw [← Nat.div_add_mod m Y, e1, e2, Nat.mul_comm]
  · rintro rfl
    rw [hm_mod hb, hm_div hb]

section
variable {K : Type} [Scalar K]

theorem impl_bswap (xs ys : Ports) :
    Implements (fun L v => if xs.prod = 1 ∨ ys.prod = 1 then v else
      v.map fun e => (e.1 - e.1 / L % (xs.prod * ys.prod) * L +
        (e.1 / L % (xs.prod * ys.prod) % ys.prod * xs.prod +
          e.1 / L % (xs.prod * ys.prod) / ys.prod) * L, e.2))
      (xs ++ ys) (ys ++ xs) (Mat.bswapMat xs ys : Mat K _ _) := by
  intro L h l v y hl
  obtain ⟨b, a, rfl⟩ : ∃ (b : Basis ys) (a : Basis xs), y = Basis.append b a :=
    ⟨_, _, (Basis.append_split y).symm⟩
  have ha := Basis.flat_lt a
  have hb := Basis.flat_lt b
  have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  -- the right-hand side reads the swapped basis state
  have hR : bsum (xs ++ ys) (fun x => (Mat.bswapMat xs ys : Mat K _ _) (Basis.append b a) x *
      get v ((h * (xs ++ ys).prod + Basis.flat x) * L + l)) =
      get v ((h * (xs ++ ys).prod + Basis.flat (Basis.append a b)) * L + l) := by
    have hx : ∀ x : Basis (xs ++ ys), (Mat.bswapMat xs ys : Mat K _ _) (Basis.append b a) x *
        get v ((h * (xs ++ ys).prod + Basis.flat x) * L + l) =
        if x = Basis.append a b then get v ((h * (xs ++ ys).prod + Basis.flat x) * L + l)
        else 0 := by
      intro x
      show (if Basis.bswap x = Basis.append b a then (1 : K) else 0) * _ = _
      have : Basis.bswap x = Basis.append b a ↔ x = Basis.append a b := by
        rw [Basis.bswap_iff, Basis.bswap_append]
      by_cases hx : x = Basis.append a b
      · rw [ite_eq_left (this.mpr hx), ite_eq_left hx, K_one_mul]
      · rw [ite_eq_right (fun e => hx (this.mp e)), ite_eq_right hx, K_zero_mul]
    rw [bsum_congr hx, bsum_ite_eq]
  rw [hR]
  simp only [flat_append, List.prod_append]
  split
  · rename_i htriv
    congr 1
    rcases htriv with h1 | h1
    · have : Basis.flat a = 0 := by omega
      rw [h1, this]; grind
    · have : Basis.flat b = 0 := by omega
      rw [h1, this]; grind
  · rename_i hnt
    have hX : 0 < xs.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) ha
    have hY : 0 < ys.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) hb
    have hXY : 0 < xs.prod * ys.prod := Nat.mul_pos hX hY
    rw [get_map, get_eq_lsum]
    apply lsum_congr
    intro e _
    have hm : e.1 / L % (xs.prod * ys.prod) < xs.prod * ys.prod := Nat.mod_lt _ hXY
    have hl' : e.1 % L < L := Nat.mod_lt _ hL
    have hab : Basis.flat a * ys.prod + Basis.flat b < xs.prod * ys.prod := by
      have : (Basis.flat a + 1) * ys.prod ≤ xs.prod * ys.prod := Nat.mul_le_mul_right _ ha
      rw [Nat.add_mul, Nat.one_mul] at this; omega
    have hba : Basis.flat b * xs.prod + Basis.flat a < xs.prod * ys.prod := by
      have : (Basis.flat b + 1) * xs.prod ≤ ys.prod * xs.prod := Nat.mul_le_mul_right _ hb
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm ys.prod] at this; omega
    simp only
    rw [enc_replace, Nat.mul_comm ys.prod xs.prod]
    have k1 := enc_inj (h := e.1 / L / (xs.prod * ys.prod)) (h' := h) (swap_lt hY hm) hl' hba hl
    have k2 := eq_enc_iff (n := e.1) (h := h) hab hl
    have k3 := swap_iff hm ha hb
    by_cases hc : e.1 / L / (xs.prod * ys.prod) = h ∧
        e.1 / L % (xs.prod * ys.prod) = Basis.flat a * ys.prod + Basis.flat b ∧ e.1 % L = l
    · rw [ite_eq_left (k1.mpr ⟨hc.1, k3.mpr hc.2.1, hc.2.2⟩), ite_eq_left (k2.mpr hc)]
    · rw [ite_eq_right (fun hh => hc ⟨(k1.mp hh).1, k3.mp (k1.mp hh).2.1, (k1.mp hh).2.2⟩),
        ite_eq_right (fun hh => hc (k2.mp hh))]

end

/-! ### Main theorem -/

theorem flat_regroup {xs ys : Ports} (h : xs.prod = ys.prod) (x : Basis xs) :
    Basis.flat (Basis.regroup h x) = Basis.flat x := by
  unfold Basis.regroup
  rw [Basis.flat_unflat]
  rfl

section
variable {K : Type} [Scalar K] [CliffordT K] [DecidableEq K]

/-- **The simulator computes the matrix semantics**: `run c false` implements `denote c` and
`run c true` implements `(denote c)†`, on the middle block at every stride. -/
theorem run_spec : ∀ {xs ys : Ports} (c : Circuit xs ys),
    Implements (fun L v => run c false L v) xs ys (c.denote : Mat K xs ys) ∧
    Implements (fun L v => run c true L v) ys xs (c.denote : Mat K xs ys)†
  | _, _, .id xs => by
    have hid := impl_relabel (K := K) (fun x : Basis xs => x) (fun x => x)
      (fun _ _ => Iff.rfl) (fun _ => rfl) rfl
    rw [Mat.ofFun_id] at hid
    refine ⟨hid, ?_⟩
    rw [Circuit.denote_id, Mat.adj_id]
    exact hid
  | _, _, .gate g =>
    ⟨impl_gateAct g g.ports g.mat (gateAct_spec g) (gateAct_lt g),
     impl_gateAct g.adj g.ports (g.mat)† (gateAct_adj_spec g) (gateAct_adj_lt g)⟩
  | _, _, .bswap xs ys => by
    refine ⟨impl_bswap xs ys, ?_⟩
    rw [Circuit.denote_bswap, Mat.adj_bswapMat]
    exact impl_bswap ys xs
  | _, _, .regroup xs ys h => by
    refine ⟨impl_relabel (Basis.regroup h) (Basis.regroup h.symm) (Basis.regroup_iff h)
      (flat_regroup h.symm) h, ?_⟩
    show Implements _ ys xs (Mat.ofFun (Basis.regroup h) : Mat K xs ys)†
    rw [Mat.adj_ofFun (Basis.regroup h) (Basis.regroup h.symm) (Basis.regroup_iff h)]
    exact impl_relabel (Basis.regroup h.symm) (Basis.regroup h) (Basis.regroup_iff h.symm)
      (flat_regroup h) h.symm
  | _, _, .comp c₁ c₂ => by
    constructor
    · show Implements (fun L v => run c₂ false L (run c₁ false L v)) _ _ _
      exact impl_comp (run_spec c₁).1 (run_spec c₂).1
    · show Implements (fun L v => run c₁ true L (run c₂ true L v)) _ _ _
      rw [Circuit.denote_comp, Mat.adj_mul]
      exact impl_comp (run_spec c₂).2 (run_spec c₁).2
  | _, _, .par (us := us) (vs := vs) c₁ c₂ => by
    constructor
    · show Implements (fun L v => run c₁ false (L * vs.prod) (run c₂ false L v)) _ _ _
      exact impl_par (run_spec c₁).1 (run_spec c₂).1
    · show Implements (fun L v => run c₁ true (L * us.prod) (run c₂ true L v)) _ _ _
      rw [Circuit.denote_par, Mat.adj_kron]
      exact impl_par (run_spec c₁).2 (run_spec c₂).2
  | _, _, .mux c₀ c₁ => by
    constructor
    · show Implements (fun L v => run c₀ false (2 * L) (v.filter fun e => e.1 / L % 2 == 0) ++
        run c₁ false (2 * L) (v.filter fun e => e.1 / L % 2 != 0)) _ _ _
      exact impl_mux (run_spec c₀).1 (run_spec c₁).1
    · show Implements (fun L v => run c₀ true (2 * L) (v.filter fun e => e.1 / L % 2 == 0) ++
        run c₁ true (2 * L) (v.filter fun e => e.1 / L % 2 != 0)) _ _ _
      rw [Circuit.denote_mux, Mat.adj_mux]
      exact impl_mux (run_spec c₀).2 (run_spec c₁).2
  | _, _, .adjoint c => by
    constructor
    · show Implements (fun L v => run c true L v) _ _ _
      exact (run_spec c).2
    · show Implements (fun L v => run c false L v) _ _ _
      rw [Circuit.denote_adjoint, Mat.adj_adj]
      exact (run_spec c).1

/-- Entrywise form of `apply`, with an arbitrary outer tag `h` (used for batched columns). -/
theorem apply_get {xs ys : Ports} (c : Circuit xs ys) (v : SVec K) (h : Nat) (y : Basis ys) :
    get (apply c v) (h * ys.prod + Basis.flat y) =
      bsum xs (fun x => (c.denote : Mat K xs ys) y x * get v (h * xs.prod + Basis.flat x)) := by
  have := (run_spec c).1 1 h 0 v y Nat.one_pos
  simp only [Nat.mul_one, Nat.add_zero] at this
  unfold apply
  rw [get_merge]
  exact this

/-- The dense vector of a sparse one. -/
def toVec (xs : Ports) (v : SVec K) : Vec K xs := fun x _ => get v (Basis.flat x)

/-- **Step-action equivalence**: simulating `c` on `v` is multiplying by `denote c`. -/
theorem apply_eq_denote {xs ys : Ports} (c : Circuit xs ys) (v : SVec K) :
    toVec ys (apply c v) = (c.denote : Mat K xs ys) ⬝ toVec xs v := by
  ext y u
  have := apply_get c v 0 y
  simp only [Nat.zero_mul, Nat.zero_add] at this
  rw [Mat.mul_apply]
  exact this

/-- A basis input `|h, x⟩` comes out as column `x` of `denote c`, still tagged by `h`. -/
theorem apply_basis {xs ys : Ports} (c : Circuit xs ys) (h : Nat) (x : Basis xs) (y : Basis ys) :
    get (apply c [(h * xs.prod + Basis.flat x, (1 : K))]) (h * ys.prod + Basis.flat y) =
      (c.denote : Mat K xs ys) y x := by
  rw [apply_get]
  have e : ∀ x' : Basis xs, (c.denote : Mat K xs ys) y x' *
      get [(h * xs.prod + Basis.flat x, (1 : K))] (h * xs.prod + Basis.flat x') =
      if x = x' then (c.denote : Mat K xs ys) y x' else 0 := by
    intro x'
    rw [get_single]
    by_cases hx : x = x'
    · subst hx; simp
    · have hne : h * xs.prod + Basis.flat x ≠ h * xs.prod + Basis.flat x' := by
        intro e
        exact hx (Basis.toFin_injective (Fin.ext (by simp only [Basis.toFin]; omega)))
      rw [ite_eq_right_iff.mpr (fun h' => absurd h' hne), ite_eq_right_iff.mpr (fun h' => absurd h' hx)]
      simp
  rw [bsum_congr e, bsum_ite_eq']

omit [CliffordT K] [DecidableEq K] in
theorem lsum_range_ite (f : Nat → K) (i : Nat) : ∀ N : Nat,
    lsum (List.range N) (fun j => if j = i then f j else 0) = if i < N then f i else 0
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, lsum_append, lsum_range_ite f i N, lsum_cons, lsum_nil, K_add_zero]
    by_cases h1 : i < N
    · have h2 : i < N + 1 := by omega
      have h3 : N ≠ i := by omega
      simp [h1, h2, h3]
    · by_cases h4 : N = i
      · subst h4; simp
      · have h2 : ¬ i < N + 1 := by omega
        simp [h1, h2, h4]

/-- **Batched columns** (`Channel.columns`): running `c` once on `Σ_j |j, idx j⟩` produces, in
block `i`, exactly column `idx i` of `denote c`. -/
theorem apply_batch {xs ys : Ports} (c : Circuit xs ys) (idx : Nat → Basis xs) (N i : Nat)
    (hi : i < N) (y : Basis ys) :
    get (apply c ((List.range N).map fun j => (j * xs.prod + Basis.flat (idx j), (1 : K))))
        (i * ys.prod + Basis.flat y) = (c.denote : Mat K xs ys) y (idx i) := by
  rw [apply_get]
  have e : ∀ x' : Basis xs, (c.denote : Mat K xs ys) y x' *
      get ((List.range N).map fun j => (j * xs.prod + Basis.flat (idx j), (1 : K)))
        (i * xs.prod + Basis.flat x') =
      if idx i = x' then (c.denote : Mat K xs ys) y x' else 0 := by
    intro x'
    rw [get_eq_lsum, lsum_map]
    dsimp only
    have e2 : ∀ j, (if j * xs.prod + Basis.flat (idx j) = i * xs.prod + Basis.flat x' then
        (1 : K) else 0) = if j = i then (if idx i = x' then 1 else 0) else 0 := by
      intro j
      by_cases hj : j = i
      · subst hj
        by_cases hx : idx j = x'
        · subst hx; simp
        · have hne : j * xs.prod + Basis.flat (idx j) ≠ j * xs.prod + Basis.flat x' := by
            intro e
            exact hx (Basis.toFin_injective (Fin.ext (by simp only [Basis.toFin]; omega)))
          rw [ite_eq_right hne, ite_eq_left rfl, ite_eq_right hx]
      · have hne : j * xs.prod + Basis.flat (idx j) ≠ i * xs.prod + Basis.flat x' := by
          intro e
          have := congrArg (· / xs.prod) e
          rw [hm_div (Basis.flat_lt _), hm_div (Basis.flat_lt _)] at this
          exact hj this
        rw [ite_eq_right hne, ite_eq_right hj]
    simp only [e2]
    rw [lsum_range_ite (fun _ => if idx i = x' then (1 : K) else 0) i N]
    by_cases hx : idx i = x' <;> simp [hi, hx]
  rw [bsum_congr e, bsum_ite_eq']

end

end Sim

end Qif
