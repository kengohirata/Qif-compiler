import QifProof.Semantics.Asn
import QifProof.Linear.Perm

/-!
# Bit lists: sums and the bridge to basis states

The machine's physical wires are qubits, so a basis state of `k` wires is a bit list of length
`k`.  `bitsum n f` sums `f` over all bit lists of length `n`.  `Basis.bits` forgets a basis state
of a qubit port list to its bit list; on port lists of qubits (`AllTwo`) it is a bijection onto
the lists of the right length (`bits_inj`, `bits_surj`, `bsum_bits`).
-/

namespace Qif

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- `Σ` over all bit lists of length `n`. -/
def bitsum : Nat → (List Bool → K) → K
  | 0, f => f []
  | n + 1, f => bitsum n (fun l => f (false :: l)) + bitsum n (fun l => f (true :: l))

theorem bitsum_congr : {n : Nat} → {f g : List Bool → K} →
    (∀ l, l.length = n → f l = g l) → bitsum n f = bitsum n g
  | 0, f, g, h => h [] rfl
  | n + 1, f, g, h => by
    simp only [bitsum]
    rw [bitsum_congr (fun l hl => h (false :: l) (by simp [hl])),
      bitsum_congr (fun l hl => h (true :: l) (by simp [hl]))]

@[simp] theorem bitsum_zero : (n : Nat) → bitsum n (fun _ => (0 : K)) = 0
  | 0 => rfl
  | n + 1 => by simp only [bitsum, bitsum_zero n]; grind

theorem bitsum_add : (n : Nat) → (f g : List Bool → K) →
    bitsum n (fun l => f l + g l) = bitsum n f + bitsum n g
  | 0, _, _ => rfl
  | n + 1, f, g => by
    simp only [bitsum]
    rw [bitsum_add n (fun l => f (false :: l)), bitsum_add n (fun l => f (true :: l))]
    grind

theorem bitsum_mul_left (c : K) : (n : Nat) → (f : List Bool → K) →
    c * bitsum n f = bitsum n (fun l => c * f l)
  | 0, _ => rfl
  | n + 1, f => by
    simp only [bitsum]
    rw [← bitsum_mul_left c n (fun l => f (false :: l)), ← bitsum_mul_left c n (fun l => f (true :: l))]
    grind

theorem bitsum_mul_right (c : K) (n : Nat) (f : List Bool → K) :
    bitsum n f * c = bitsum n (fun l => f l * c) := by
  rw [show bitsum n f * c = c * bitsum n f by grind, bitsum_mul_left]
  exact bitsum_congr (fun _ _ => by grind)

theorem bitsum_comm : (n m : Nat) → (f : List Bool → List Bool → K) →
    bitsum n (fun x => bitsum m (fun y => f x y)) = bitsum m (fun y => bitsum n (fun x => f x y))
  | 0, _, _ => rfl
  | n + 1, m, f => by
    simp only [bitsum]
    rw [bitsum_comm n m (fun x y => f (false :: x) y), bitsum_comm n m (fun x y => f (true :: x) y),
      ← bitsum_add]

theorem bitsum_append : (a b : Nat) → (f : List Bool → K) →
    bitsum (a + b) f = bitsum a (fun x => bitsum b (fun y => f (x ++ y)))
  | 0, b, f => by simp [bitsum]
  | a + 1, b, f => by
    rw [Nat.add_right_comm]
    simp only [bitsum]
    rw [bitsum_append a b (fun l => f (false :: l)), bitsum_append a b (fun l => f (true :: l))]
    rfl

/-- A sum of a function vanishing on all lists of length `n`. -/
theorem bitsum_eq_zero {n : Nat} {f : List Bool → K} (h : ∀ l, l.length = n → f l = 0) :
    bitsum n f = 0 := by
  rw [← bitsum_zero n]; exact bitsum_congr h

/-- Kronecker delta over bit lists of the right length. -/
theorem bitsum_ite_eq : {n : Nat} → (l : List Bool) → l.length = n → (f : List Bool → K) →
    bitsum n (fun x => if x = l then f x else 0) = f l
  | 0, [], _, f => by simp [bitsum]
  | n + 1, b :: l, hl, f => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
    simp only [bitsum]
    cases b
    · have e1 : bitsum n (fun x => if false :: x = false :: l then f (false :: x) else 0) =
          f (false :: l) := by
        rw [← bitsum_ite_eq l hl (fun x => f (false :: x))]
        exact bitsum_congr (fun x _ => by simp)
      have e2 : bitsum n (fun x => if true :: x = false :: l then f (true :: x) else (0 : K)) = 0 :=
        bitsum_eq_zero (fun x _ => by simp)
      rw [e1, e2]; grind
    · have e1 : bitsum n (fun x => if true :: x = true :: l then f (true :: x) else 0) =
          f (true :: l) := by
        rw [← bitsum_ite_eq l hl (fun x => f (true :: x))]
        exact bitsum_congr (fun x _ => by simp)
      have e2 : bitsum n (fun x => if false :: x = true :: l then f (false :: x) else (0 : K)) = 0 :=
        bitsum_eq_zero (fun x _ => by simp)
      rw [e1, e2]; grind

theorem bitsum_ite_eq' {n : Nat} (l : List Bool) (hl : l.length = n) (f : List Bool → K) :
    bitsum n (fun x => if l = x then f x else 0) = f l := by
  rw [← bitsum_ite_eq l hl f]
  refine bitsum_congr (fun x _ => ?_)
  by_cases h : x = l
  · subst h; simp
  · simp [h, Ne.symm h]

end

/-! ## Basis states of qubit wires as bit lists -/

/-- All wires are qubits. -/
def AllTwo (xs : Ports) : Prop := ∀ d ∈ xs, d = 2

theorem allTwo_qs (k : Nat) : AllTwo (qs k) := fun _ h => List.eq_of_mem_replicate h

theorem AllTwo.append {xs ys : Ports} (h₁ : AllTwo xs) (h₂ : AllTwo ys) : AllTwo (xs ++ ys) := by
  intro d h; simp only [List.mem_append] at h; rcases h with h | h; exact h₁ d h; exact h₂ d h

theorem AllTwo.tail {d : Nat} {xs : Ports} (h : AllTwo (d :: xs)) : AllTwo xs :=
  fun e he => h e (by simp [he])

theorem Ty.allTwo (A : Ty) (s : Bool) : AllTwo (A.ports s) := Ty.ports_two A s

theorem ctxPorts_allTwo (s : Bool) (Γ : Ctx) : AllTwo (ctxPorts s Γ) := by
  rw [ctxPorts_eq]; exact allTwo_qs _

namespace Basis

/-- The bit list of a basis state (`|1⟩ ↦ true`). -/
def bits : {xs : Ports} → Basis xs → List Bool
  | [], _ => []
  | _ :: _, (i, b) => (i.val == 1) :: bits b

@[simp] theorem bits_nil (b : Basis []) : bits b = [] := rfl
@[simp] theorem bits_cons {d : Nat} {xs : Ports} (i : Fin d) (b : Basis xs) :
    bits (xs := d :: xs) (i, b) = (i.val == 1) :: bits b := rfl

@[simp] theorem bits_length : {xs : Ports} → (b : Basis xs) → (bits b).length = xs.length
  | [], _ => rfl
  | _ :: _, (_, b) => by simp [bits_length b]

@[simp] theorem bits_append : {xs ys : Ports} → (a : Basis xs) → (b : Basis ys) →
    bits (append a b) = bits a ++ bits b
  | [], _, _, _ => rfl
  | _ :: _, _, (i, a), b => by simp [append, bits_append a b]

theorem bits_split {xs ys : Ports} (c : Basis (xs ++ ys)) :
    bits c = bits (split c).1 ++ bits (split c).2 := by
  rw [← bits_append, append_split]

theorem bits_split_fst {xs ys : Ports} (c : Basis (xs ++ ys)) :
    bits (split c).1 = (bits c).take xs.length := by
  rw [bits_split c, List.take_left' (bits_length _)]

theorem bits_split_snd {xs ys : Ports} (c : Basis (xs ++ ys)) :
    bits (split c).2 = (bits c).drop xs.length := by
  rw [bits_split c, List.drop_left' (bits_length _)]

theorem fin2_eq_of_beq {i j : Fin 2} (h : (i.val == 1) = (j.val == 1)) : i = j := by
  revert i j; decide

theorem bits_inj : {xs : Ports} → AllTwo xs → {a b : Basis xs} → bits a = bits b → a = b
  | [], _, (), (), _ => rfl
  | d :: xs, h, (i, a), (j, b), e => by
    have hd : d = 2 := h d (by simp)
    subst hd
    simp only [bits_cons, List.cons.injEq] at e
    rw [fin2_eq_of_beq e.1, bits_inj h.tail e.2]

theorem bits_eq_iff {xs : Ports} (h : AllTwo xs) {a b : Basis xs} : bits a = bits b ↔ a = b :=
  ⟨bits_inj h, fun e => e ▸ rfl⟩

theorem bits_surj : {xs : Ports} → AllTwo xs → (l : List Bool) → l.length = xs.length →
    ∃ b : Basis xs, bits b = l
  | [], _, [], _ => ⟨(), rfl⟩
  | d :: xs, h, c :: l, hl => by
    have hd : d = 2 := h d (by simp)
    subst hd
    obtain ⟨b, hb⟩ := bits_surj h.tail l (by simpa using hl)
    exact ⟨(if c then 1 else 0, b), by cases c <;> simp [hb]⟩

/-- Summing a function of the bit list over basis states of qubit wires. -/
theorem bsum_bits {K : Type} [Lean.Grind.CommRing K] : {xs : Ports} → AllTwo xs →
    (f : List Bool → K) → bsum xs (fun b => f (bits b)) = bitsum xs.length f
  | [], _, f => by simp [bitsum]
  | d :: xs, h, f => by
    have hd : d = 2 := h d (by simp)
    subst hd
    rw [bsum_cons, fsum_succ, fsum_succ, fsum_zero_dim]
    simp only [List.length_cons, bitsum, bits_cons]
    have e0 : ((0 : Fin 2).val == 1) = false := rfl
    have e1 : ((Fin.succ 0 : Fin 2).val == 1) = true := rfl
    rw [e0, e1, bsum_bits h.tail (fun l => f (false :: l)), bsum_bits h.tail (fun l => f (true :: l))]
    grind

end Basis

open Basis

section
variable {K : Type} [Lean.Grind.CommRing K]

/-- Kronecker delta on bit lists, summed over basis states. -/
theorem bsum_bits_ite {xs : Ports} (h : AllTwo xs) (b₀ : Basis xs) (f : Basis xs → K) :
    bsum xs (fun b => if bits b = bits b₀ then f b else 0) = f b₀ := by
  rw [← bsum_ite_eq xs b₀ f]
  exact bsum_congr (fun b => by simp only [bits_eq_iff h])

theorem len_ports (A : Ty) (s : Bool) : (A.ports s).length = A.cnt s := by
  rw [Ty.ports_eq]; simp

theorem len_ctxPorts (s : Bool) (Γ : Ctx) : (ctxPorts s Γ).length = ctxCnt s Γ := by
  rw [ctxPorts_eq]; simp

@[simp] theorem bits_pos_length {A : Ty} (b : Basis (A.ports true)) : (bits b).length = A.pos := by
  rw [bits_length, len_ports]

@[simp] theorem bits_neg_length {A : Ty} (b : Basis (A.ports false)) : (bits b).length = A.neg := by
  rw [bits_length, len_ports]

/-- Every pair of bit lists of the right lengths is the bit image of an assignment. -/
theorem exists_asn (A : Ty) {p q : List Bool} (hp : p.length = A.pos) (hq : q.length = A.neg) :
    ∃ α : Asn A, bits α.1 = p ∧ bits α.2 = q := by
  obtain ⟨b₁, h₁⟩ := bits_surj (Ty.allTwo A true) p (by rw [len_ports]; exact hp)
  obtain ⟨b₂, h₂⟩ := bits_surj (Ty.allTwo A false) q (by rw [len_ports]; exact hq)
  exact ⟨(b₁, b₂), h₁, h₂⟩

theorem asn_eq_iff {A : Ty} {α α' : Asn A} :
    (bits α.1 = bits α'.1 ∧ bits α.2 = bits α'.2) ↔ α = α' := by
  rw [bits_eq_iff (Ty.allTwo A true), bits_eq_iff (Ty.allTwo A false)]
  constructor
  · rintro ⟨h₁, h₂⟩; exact Prod.ext h₁ h₂
  · rintro rfl; exact ⟨rfl, rfl⟩

/-- Kronecker delta on the bits of an assignment. -/
theorem asum_bits_ite {A : Ty} (α₀ : Asn A) (f : Asn A → K) :
    asum A (fun α => if bits α.1 = bits α₀.1 ∧ bits α.2 = bits α₀.2 then f α else 0) = f α₀ := by
  rw [← asum_ite_eq A α₀ f]
  exact asum_congr (fun α => by simp only [asn_eq_iff])

/-- Summing a function of the bits of an assignment. -/
theorem asum_bits (A : Ty) (f : List Bool → List Bool → K) :
    asum A (fun α => f (bits α.1) (bits α.2)) =
      bitsum A.pos (fun p => bitsum A.neg (fun q => f p q)) := by
  unfold asum
  rw [bsum_bits (Ty.allTwo A true) (fun p => bsum (A.ports false) (fun q => f p (bits q))),
    len_ports]
  exact bitsum_congr (fun p _ => by rw [bsum_bits (Ty.allTwo A false), len_ports])

end

end Qif
