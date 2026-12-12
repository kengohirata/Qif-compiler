import QifProof.Algebra.Sum
import Qif.Circuit.Gate

/-!
# Computational bases of wire lists

`Basis xs` is the set of basis states of the wires `xs`, as nested pairs `(i₁, (i₂, … ()))`
(big-endian, matching the Python reference).  `bsum xs f` sums over all of them.
See `docs/architecture-plan.md` §4.1–4.2.
-/

namespace Qif

/-- Basis states of the wires `xs`. Reducible, so that `simp` sees `Basis (d :: ds)` as a pair. -/
@[reducible] def Basis : Ports → Type
  | [] => Unit
  | d :: ds => Fin d × Basis ds

namespace Basis

/-- Decidable equality, by recursion on the wire list. -/
def decEq : (xs : Ports) → DecidableEq (Basis xs)
  | [] => fun a b => isTrue (by cases a; cases b; rfl)
  | _ :: ds =>
    have : DecidableEq (Basis ds) := decEq ds
    inferInstanceAs (DecidableEq (Fin _ × Basis ds))

instance instDecidableEq {xs : Ports} : DecidableEq (Basis xs) := decEq xs

/-- Concatenation of basis states. -/
def append : {xs ys : Ports} → Basis xs → Basis ys → Basis (xs ++ ys)
  | [], _, _, b => b
  | _ :: _, _, a, b => (a.1, append a.2 b)

/-- Splitting a basis state of `xs ++ ys`. -/
def split : {xs ys : Ports} → Basis (xs ++ ys) → Basis xs × Basis ys
  | [], _, b => ((), b)
  | _ :: _, _, c => ((c.1, (split c.2).1), (split c.2).2)

@[simp] theorem append_nil_left {ys : Ports} (a : Basis []) (b : Basis ys) :
    append (xs := []) a b = b := rfl

@[simp] theorem append_cons {d : Nat} {xs ys : Ports} (i : Fin d) (a : Basis xs) (b : Basis ys) :
    append (xs := d :: xs) (i, a) b = (i, append a b) := rfl

@[simp] theorem split_nil_left {ys : Ports} (b : Basis ([] ++ ys)) :
    split (xs := []) b = ((), b) := rfl

@[simp] theorem split_cons {d : Nat} {xs ys : Ports} (i : Fin d) (c : Basis (xs ++ ys)) :
    split (xs := d :: xs) (ys := ys) (i, c) = ((i, (split c).1), (split c).2) := rfl

@[simp] theorem split_append : {xs ys : Ports} → (a : Basis xs) → (b : Basis ys) →
    split (append a b) = (a, b)
  | [], _, (), _ => rfl
  | _ :: xs, _, (i, a), b => by
    show ((i, (split (append a b)).1), (split (append a b)).2) = ((i, a), b)
    rw [split_append (xs := xs) a b]

@[simp] theorem append_split : {xs ys : Ports} → (c : Basis (xs ++ ys)) →
    append (split c).1 (split c).2 = c
  | [], _, _ => rfl
  | _ :: xs, _, (i, c) => by
    show (i, append (split c).1 (split c).2) = (i, c)
    rw [append_split (xs := xs) c]

theorem split_injective {xs ys : Ports} {c c' : Basis (xs ++ ys)} (h : split c = split c') :
    c = c' := by
  rw [← append_split c, ← append_split c', h]

theorem append_inj {xs ys : Ports} {a a' : Basis xs} {b b' : Basis ys} :
    append a b = append a' b' ↔ a = a' ∧ b = b' := by
  constructor
  · intro h
    have := congrArg split h
    simp only [split_append, Prod.mk.injEq] at this
    exact this
  · rintro ⟨rfl, rfl⟩; rfl

/-- Swap the two blocks of a basis state. -/
def bswap {xs ys : Ports} (c : Basis (xs ++ ys)) : Basis (ys ++ xs) :=
  append (split c).2 (split c).1

@[simp] theorem bswap_append {xs ys : Ports} (a : Basis xs) (b : Basis ys) :
    bswap (xs := xs) (ys := ys) (append a b) = append b a := by
  simp [bswap]

@[simp] theorem bswap_bswap {xs ys : Ports} (c : Basis (xs ++ ys)) :
    bswap (xs := ys) (ys := xs) (bswap c) = c := by
  simp [bswap]

/-! ### Enumeration and decidable quantification -/

/-- All basis states, in lexicographic (big-endian) order. -/
def all : (xs : Ports) → List (Basis xs)
  | [] => [()]
  | d :: ds => (finAll d).flatMap fun i => (all ds).map fun b => (i, b)

theorem mem_all : {xs : Ports} → (b : Basis xs) → b ∈ all xs
  | [], () => List.mem_singleton.mpr rfl
  | _ :: _, (i, b) => by
    simp only [all, List.mem_flatMap, List.mem_map]
    exact ⟨i, mem_finAll i, b, mem_all b, rfl⟩

instance decForall {xs : Ports} (P : Basis xs → Prop) [DecidablePred P] :
    Decidable (∀ b, P b) :=
  decidable_of_iff (∀ b ∈ all xs, P b) ⟨fun h b => h b (mem_all b), fun h b _ => h b⟩

/-! ### Flat big-endian index -/

/-- The big-endian flat index `Σ iₖ · (dims after k)`. -/
def flat : {xs : Ports} → Basis xs → Nat
  | [], () => 0
  | _ :: ds, (i, b) => ds.prod * i.val + flat b

theorem flat_lt : {xs : Ports} → (b : Basis xs) → flat b < xs.prod
  | [], () => by decide
  | d :: ds, (i, b) => by
    have h1 := flat_lt b
    have h2 := i.isLt
    simp only [flat, List.prod_cons]
    have : ds.prod * i.val + ds.prod ≤ d * ds.prod := by
      rw [← Nat.mul_succ, Nat.mul_comm]
      exact Nat.mul_le_mul_right _ h2
    omega

/-- The flat index as an element of `Fin (xs.prod)`. -/
def toFin {xs : Ports} (b : Basis xs) : Fin xs.prod := ⟨flat b, flat_lt b⟩

/-- Inverse of `toFin`. -/
def unflat : (xs : Ports) → Fin xs.prod → Basis xs
  | [], _ => ()
  | d :: ds, n =>
    have hpos : 0 < ds.prod := by
      have := n.isLt; simp only [List.prod_cons] at this
      exact Nat.pos_of_ne_zero fun h => by simp [h] at this
    (⟨n.val / ds.prod, by
        have := n.isLt; simp only [List.prod_cons] at this
        exact (Nat.div_lt_iff_lt_mul hpos).mpr this⟩,
     unflat ds ⟨n.val % ds.prod, Nat.mod_lt _ hpos⟩)

theorem unflat_toFin : {xs : Ports} → (b : Basis xs) → unflat xs (toFin b) = b
  | [], () => rfl
  | d :: ds, (i, b) => by
    have h1 := flat_lt b
    simp only [toFin, unflat, flat]
    have hpos : 0 < ds.prod := Nat.lt_of_le_of_lt (Nat.zero_le _) h1
    have e1 : (ds.prod * i.val + flat b) / ds.prod = i.val := by
      rw [Nat.mul_add_div hpos, Nat.div_eq_of_lt h1, Nat.add_zero]
    have e2 : (ds.prod * i.val + flat b) % ds.prod = flat b := by
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt h1]
    congr 1
    · exact Fin.ext e1
    · have := unflat_toFin b
      simp only [toFin] at this
      simp only [e2]
      exact this

theorem flat_unflat : (xs : Ports) → (n : Fin xs.prod) → flat (unflat xs n) = n.val
  | [], n => by
    have := n.isLt
    simp only [List.prod_nil] at this
    show 0 = n.val; omega
  | d :: ds, n => by
    show ds.prod * (n.val / ds.prod) + flat (unflat ds _) = n.val
    rw [flat_unflat ds]
    exact Nat.div_add_mod n.val ds.prod

theorem toFin_unflat (xs : Ports) (n : Fin xs.prod) : toFin (unflat xs n) = n :=
  Fin.ext (flat_unflat xs n)

theorem toFin_injective {xs : Ports} {a b : Basis xs} (h : toFin a = toFin b) : a = b := by
  rw [← unflat_toFin a, ← unflat_toFin b, h]

end Basis

/-! ### Sums over basis states -/

section BSum
variable {K : Type} [Lean.Grind.CommRing K]

/-- `Σ_{b ∈ Basis xs} f b`. -/
def bsum (xs : Ports) (f : Basis xs → K) : K := lsum (Basis.all xs) f

@[simp] theorem bsum_nil (f : Basis [] → K) : bsum [] f = f () := by
  simp [bsum, Basis.all]

theorem bsum_cons (d : Nat) (ds : Ports) (f : Basis (d :: ds) → K) :
    bsum (d :: ds) f = fsum d (fun i => bsum ds (fun b => f (i, b))) := by
  simp [bsum, Basis.all, lsum_flatMap, fsum]

/-- A single wire. -/
@[simp] theorem bsum_single (d : Nat) (f : Basis [d] → K) :
    bsum [d] f = fsum d (fun i => f (i, ())) := by
  rw [bsum_cons]; simp

/-- Fubini over a concatenation of wire lists. -/
theorem bsum_append : (xs : Ports) → {ys : Ports} → (f : Basis (xs ++ ys) → K) →
    bsum (xs ++ ys) f = bsum xs (fun a => bsum ys (fun b => f (Basis.append a b)))
  | [], _, f => by simp
  | d :: ds, ys, f => by
    show bsum (d :: (ds ++ ys)) f = _
    rw [bsum_cons, bsum_cons]
    congr 1; funext i
    exact bsum_append ds (fun c => f (i, c))

theorem bsum_congr {xs : Ports} {f g : Basis xs → K} (h : ∀ b, f b = g b) :
    bsum xs f = bsum xs g := by
  rw [show f = g from funext h]

@[simp] theorem bsum_zero (xs : Ports) : bsum xs (fun _ => (0 : K)) = 0 := lsum_zero _

theorem bsum_add (xs : Ports) (f g : Basis xs → K) :
    bsum xs (fun b => f b + g b) = bsum xs f + bsum xs g := lsum_add _ _ _

theorem bsum_mul_left (c : K) (xs : Ports) (f : Basis xs → K) :
    c * bsum xs f = bsum xs (fun b => c * f b) := lsum_mul_left _ _ _

theorem bsum_mul_right (c : K) (xs : Ports) (f : Basis xs → K) :
    bsum xs f * c = bsum xs (fun b => f b * c) := lsum_mul_right _ _ _

theorem bsum_comm (xs ys : Ports) (f : Basis xs → Basis ys → K) :
    bsum xs (fun a => bsum ys (fun b => f a b)) = bsum ys (fun b => bsum xs (fun a => f a b)) :=
  lsum_comm _ _ _

theorem bsum_fsum_comm (xs : Ports) (n : Nat) (f : Basis xs → Fin n → K) :
    bsum xs (fun a => fsum n (fun i => f a i)) = fsum n (fun i => bsum xs (fun a => f a i)) :=
  lsum_comm _ _ _

theorem bsum_star {K : Type} [Scalar K] (xs : Ports) (f : Basis xs → K) :
    star (bsum xs f) = bsum xs (fun b => star (f b)) := lsum_star _ _

/-- Kronecker delta over basis states. -/
@[simp] theorem bsum_ite_eq : (xs : Ports) → (b₀ : Basis xs) → (f : Basis xs → K) →
    bsum xs (fun b => if b = b₀ then f b else 0) = f b₀
  | [], (), f => by simp
  | d :: ds, (i₀, b₀), f => by
    rw [bsum_cons]
    have : ∀ i : Fin d, bsum ds (fun b => if ((i, b) : Basis (d :: ds)) = (i₀, b₀) then f (i, b)
        else 0) = if i = i₀ then f (i, b₀) else 0 := by
      intro i
      by_cases h : i = i₀
      · subst h
        have := bsum_ite_eq ds b₀ (fun b => f (i, b))
        simp only [Prod.mk.injEq, true_and]
        exact this
      · simp [Prod.mk.injEq, h]
    refine Eq.trans ?_ (fsum_ite_eq d i₀ (fun i => f (i, b₀)))
    congr 1; funext i; exact this i

@[simp] theorem bsum_ite_eq' (xs : Ports) (b₀ : Basis xs) (f : Basis xs → K) :
    bsum xs (fun b => if b₀ = b then f b else 0) = f b₀ := by
  have : (fun b => if b₀ = b then f b else 0) = (fun b => if b = b₀ then f b else 0) := by
    funext b; by_cases h : b = b₀
    · simp [h]
    · have h' : ¬ b₀ = b := fun e => h e.symm
      simp [h, h']
  rw [this, bsum_ite_eq]

/-- Reindexing a sum along a bijection given by an inverse pair. -/
theorem bsum_bij {xs ys : Ports} (σ : Basis xs → Basis ys) (τ : Basis ys → Basis xs)
    (hτσ : ∀ a, τ (σ a) = a) (hστ : ∀ b, σ (τ b) = b) (f : Basis ys → K) :
    bsum ys f = bsum xs (fun a => f (σ a)) := by
  have e : ∀ b, f b = bsum xs (fun a => if σ a = b then f (σ a) else 0) := by
    intro b
    have : (fun a => if σ a = b then f (σ a) else 0) = (fun a => if a = τ b then f b else 0) := by
      funext a
      by_cases h : a = τ b
      · subst h; simp [hστ]
      · have h' : ¬ σ a = b := fun e => h (by rw [← e, hτσ])
        simp [h, h']
    rw [this, bsum_ite_eq]
  rw [bsum_congr e, bsum_comm]
  apply bsum_congr; intro a
  exact bsum_ite_eq' ys (σ a) (fun _ => f (σ a))

theorem bsum_ite_const (xs : Ports) (p : Prop) [Decidable p] (f : Basis xs → K) :
    bsum xs (fun b => if p then f b else 0) = if p then bsum xs f else 0 := by
  by_cases h : p <;> simp [h, bsum_zero]

end BSum

end Qif
