import Qif.Algebra.Scalar

/-!
# The exact scalar field `ℚ(ζ₈) = ℚ(√2, i)`

An element is `a + b ω + c ω² + d ω³` with `ω = e^{iπ/4}`, `ω⁴ = −1` and `a b c d : ℚ`.
Multiplication is polynomial multiplication modulo `x⁴ + 1`; conjugation is `ω ↦ ω⁷ = −ω³`.
Equality is structural, hence decidable, and `decide +kernel` evaluates it.
See `docs/architecture-plan.md` §3.
-/

namespace Qif

/-- `a + b ω + c ω² + d ω³ ∈ ℚ(ζ₈)`. -/
@[ext] structure QOmega where
  a : Rat
  b : Rat
  c : Rat
  d : Rat
  deriving DecidableEq, Repr

/-- Alias used in the milestone description. -/
abbrev Qzeta8 := QOmega
/-- Alias: the algebraic complex numbers used for exact simulation. -/
abbrev AlgC := QOmega

namespace QOmega

instance instOfNat (n : Nat) : OfNat QOmega n := ⟨⟨(n : Rat), 0, 0, 0⟩⟩
instance : NatCast QOmega := ⟨fun n => ⟨(n : Rat), 0, 0, 0⟩⟩
instance : IntCast QOmega := ⟨fun n => ⟨(n : Rat), 0, 0, 0⟩⟩
instance : Add QOmega := ⟨fun x y => ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩⟩
instance : Neg QOmega := ⟨fun x => ⟨-x.a, -x.b, -x.c, -x.d⟩⟩
instance : Sub QOmega := ⟨fun x y => ⟨x.a - y.a, x.b - y.b, x.c - y.c, x.d - y.d⟩⟩
instance : Mul QOmega := ⟨fun x y =>
  ⟨x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b,
   x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c,
   x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d,
   x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a⟩⟩
instance : SMul Nat QOmega :=
  ⟨fun n x => ⟨(n : Rat) * x.a, (n : Rat) * x.b, (n : Rat) * x.c, (n : Rat) * x.d⟩⟩
instance : SMul Int QOmega :=
  ⟨fun n x => ⟨(n : Rat) * x.a, (n : Rat) * x.b, (n : Rat) * x.c, (n : Rat) * x.d⟩⟩

/-- Natural-number powers by repeated multiplication. -/
def npow (x : QOmega) : Nat → QOmega
  | 0 => 1
  | n + 1 => npow x n * x

instance : HPow QOmega Nat QOmega := ⟨npow⟩

/-- Complex conjugation `ω ↦ ω⁷ = −ω³`. -/
def conj (x : QOmega) : QOmega := ⟨x.a, -x.d, -x.c, -x.b⟩

/-- The embedding `ℚ → ℚ(ζ₈)`. -/
def ofRat (q : Rat) : QOmega := ⟨q, 0, 0, 0⟩

/-! ### Component lemmas (one `OfNat` family only, see plan §3.3) -/

@[simp] theorem ofNat_a (n : Nat) : (OfNat.ofNat n : QOmega).a = (n : Rat) := rfl
@[simp] theorem ofNat_b (n : Nat) : (OfNat.ofNat n : QOmega).b = 0 := rfl
@[simp] theorem ofNat_c (n : Nat) : (OfNat.ofNat n : QOmega).c = 0 := rfl
@[simp] theorem ofNat_d (n : Nat) : (OfNat.ofNat n : QOmega).d = 0 := rfl
@[simp] theorem zero_a : (0 : QOmega).a = 0 := rfl
@[simp] theorem zero_b : (0 : QOmega).b = 0 := rfl
@[simp] theorem zero_c : (0 : QOmega).c = 0 := rfl
@[simp] theorem zero_d : (0 : QOmega).d = 0 := rfl
@[simp] theorem one_a : (1 : QOmega).a = 1 := rfl
@[simp] theorem one_b : (1 : QOmega).b = 0 := rfl
@[simp] theorem one_c : (1 : QOmega).c = 0 := rfl
@[simp] theorem one_d : (1 : QOmega).d = 0 := rfl
@[simp] theorem natCast_a (n : Nat) : (n : QOmega).a = (n : Rat) := rfl
@[simp] theorem natCast_b (n : Nat) : (n : QOmega).b = 0 := rfl
@[simp] theorem natCast_c (n : Nat) : (n : QOmega).c = 0 := rfl
@[simp] theorem natCast_d (n : Nat) : (n : QOmega).d = 0 := rfl
@[simp] theorem intCast_a (n : Int) : (n : QOmega).a = (n : Rat) := rfl
@[simp] theorem intCast_b (n : Int) : (n : QOmega).b = 0 := rfl
@[simp] theorem intCast_c (n : Int) : (n : QOmega).c = 0 := rfl
@[simp] theorem intCast_d (n : Int) : (n : QOmega).d = 0 := rfl
@[simp] theorem add_a (x y : QOmega) : (x + y).a = x.a + y.a := rfl
@[simp] theorem add_b (x y : QOmega) : (x + y).b = x.b + y.b := rfl
@[simp] theorem add_c (x y : QOmega) : (x + y).c = x.c + y.c := rfl
@[simp] theorem add_d (x y : QOmega) : (x + y).d = x.d + y.d := rfl
@[simp] theorem neg_a (x : QOmega) : (-x).a = -x.a := rfl
@[simp] theorem neg_b (x : QOmega) : (-x).b = -x.b := rfl
@[simp] theorem neg_c (x : QOmega) : (-x).c = -x.c := rfl
@[simp] theorem neg_d (x : QOmega) : (-x).d = -x.d := rfl
@[simp] theorem sub_a (x y : QOmega) : (x - y).a = x.a - y.a := rfl
@[simp] theorem sub_b (x y : QOmega) : (x - y).b = x.b - y.b := rfl
@[simp] theorem sub_c (x y : QOmega) : (x - y).c = x.c - y.c := rfl
@[simp] theorem sub_d (x y : QOmega) : (x - y).d = x.d - y.d := rfl
@[simp] theorem mul_a (x y : QOmega) :
    (x * y).a = x.a * y.a - x.b * y.d - x.c * y.c - x.d * y.b := rfl
@[simp] theorem mul_b (x y : QOmega) :
    (x * y).b = x.a * y.b + x.b * y.a - x.c * y.d - x.d * y.c := rfl
@[simp] theorem mul_c (x y : QOmega) :
    (x * y).c = x.a * y.c + x.b * y.b + x.c * y.a - x.d * y.d := rfl
@[simp] theorem mul_d (x y : QOmega) :
    (x * y).d = x.a * y.d + x.b * y.c + x.c * y.b + x.d * y.a := rfl
@[simp] theorem nsmul_a (n : Nat) (x : QOmega) : (n • x).a = (n : Rat) * x.a := rfl
@[simp] theorem nsmul_b (n : Nat) (x : QOmega) : (n • x).b = (n : Rat) * x.b := rfl
@[simp] theorem nsmul_c (n : Nat) (x : QOmega) : (n • x).c = (n : Rat) * x.c := rfl
@[simp] theorem nsmul_d (n : Nat) (x : QOmega) : (n • x).d = (n : Rat) * x.d := rfl
@[simp] theorem zsmul_a (n : Int) (x : QOmega) : (n • x).a = (n : Rat) * x.a := rfl
@[simp] theorem zsmul_b (n : Int) (x : QOmega) : (n • x).b = (n : Rat) * x.b := rfl
@[simp] theorem zsmul_c (n : Int) (x : QOmega) : (n • x).c = (n : Rat) * x.c := rfl
@[simp] theorem zsmul_d (n : Int) (x : QOmega) : (n • x).d = (n : Rat) * x.d := rfl
@[simp] theorem conj_a (x : QOmega) : (conj x).a = x.a := rfl
@[simp] theorem conj_b (x : QOmega) : (conj x).b = -x.d := rfl
@[simp] theorem conj_c (x : QOmega) : (conj x).c = -x.c := rfl
@[simp] theorem conj_d (x : QOmega) : (conj x).d = -x.b := rfl
@[simp] theorem ofRat_a (q : Rat) : (ofRat q).a = q := rfl
@[simp] theorem ofRat_b (q : Rat) : (ofRat q).b = 0 := rfl
@[simp] theorem ofRat_c (q : Rat) : (ofRat q).c = 0 := rfl
@[simp] theorem ofRat_d (q : Rat) : (ofRat q).d = 0 := rfl

theorem pow_zero' (x : QOmega) : x ^ 0 = 1 := rfl
theorem pow_succ' (x : QOmega) (n : Nat) : x ^ (n + 1) = x ^ n * x := rfl

/-- Componentwise extensionality, then `simp`, then `grind` over `ℚ`. -/
macro "qo" : tactic => `(tactic| (ext <;> (try simp) <;> grind))

instance instCommRing : Lean.Grind.CommRing QOmega where
  add_zero x := by qo
  add_comm x y := by qo
  add_assoc x y z := by qo
  mul_assoc x y z := by qo
  mul_one x := by qo
  one_mul x := by qo
  left_distrib x y z := by qo
  right_distrib x y z := by qo
  zero_mul x := by qo
  mul_zero x := by qo
  pow_zero := pow_zero'
  pow_succ := pow_succ'
  ofNat_succ n := by qo
  ofNat_eq_natCast _ := rfl
  nsmul_eq_natCast_mul n x := by qo
  neg_add_cancel x := by qo
  sub_eq_add_neg x y := by qo
  neg_zsmul i x := by qo
  zsmul_natCast_eq_nsmul n x := by ext <;> simp [Rat.intCast_natCast]
  intCast_neg i := by qo
  mul_comm x y := by qo

instance instScalar : Scalar QOmega where
  toCommRing := instCommRing
  star := conj
  star_star x := by qo
  star_add x y := by qo
  star_mul x y := by qo
  star_one := by qo
  ofRat := ofRat
  ofRat_add p q := by qo
  ofRat_mul p q := by qo
  ofRat_one := by qo
  ofRat_zero := by qo
  star_ofRat q := by qo

/-- `ω = e^{iπ/4}`. -/
def omega : QOmega := ⟨0, 1, 0, 0⟩

instance instCliffordT : CliffordT QOmega where
  ω := omega
  ω_pow4 := by decide +kernel
  star_ω := by decide +kernel

@[simp] theorem star_eq_conj (x : QOmega) : Scalar.star x = conj x := rfl

/-! ### Norm and positivity

The real subfield is `ℚ(√2)`: `x` is real iff `x.c = 0 ∧ x.d = −x.b`, and then
`x = x.a + x.b √2` (because `√2 = ω − ω³`). -/

/-- `|x|² = x̄ x`. -/
def normSq (x : QOmega) : QOmega := conj x * x

/-- `x` is fixed by conjugation, i.e. `x ∈ ℚ(√2)`. -/
def IsReal (x : QOmega) : Prop := x.c = 0 ∧ x.d = -x.b

instance (x : QOmega) : Decidable x.IsReal := inferInstanceAs (Decidable (_ ∧ _))

/-- `x = a + b√2 ≥ 0` (for real `x`), decided exactly with rational arithmetic. -/
def Nonneg (x : QOmega) : Prop :=
  x.IsReal ∧ ((0 ≤ x.a ∧ 0 ≤ x.b) ∨ (0 ≤ x.a ∧ 2 * (x.b * x.b) ≤ x.a * x.a) ∨
    (0 ≤ x.b ∧ x.a * x.a ≤ 2 * (x.b * x.b)))

instance (x : QOmega) : Decidable x.Nonneg := inferInstanceAs (Decidable (_ ∧ _))

theorem isReal_iff_conj (x : QOmega) : x.IsReal ↔ conj x = x := by
  constructor
  · rintro ⟨hc, hd⟩; ext <;> simp <;> grind
  · intro h
    have hc := congrArg QOmega.c h
    have hd := congrArg QOmega.d h
    simp at hc hd
    exact ⟨by grind, by grind⟩

private theorem rat_mul_self_nonneg (q : Rat) : 0 ≤ q * q := by
  rcases Rat.le_total (a := 0) (b := q) with h | h
  · exact Rat.mul_nonneg h h
  · have h' : 0 ≤ -q := by grind
    have := Rat.mul_nonneg h' h'
    grind

@[simp] theorem normSq_a (x : QOmega) :
    (normSq x).a = x.a * x.a + x.b * x.b + x.c * x.c + x.d * x.d := by
  simp [normSq]; grind

theorem normSq_isReal (x : QOmega) : (normSq x).IsReal := by
  constructor <;> simp [normSq] <;> grind

/-- The norm `A + B√2` of `|x|²` satisfies `A² − 2B² = p² + q²` (it is `|x · σ(x)|²` for the
Galois automorphism `σ : √2 ↦ −√2`), hence `|x|² ≥ 0`. -/
theorem normSq_nonneg (x : QOmega) : (normSq x).Nonneg := by
  refine ⟨normSq_isReal x, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
  · rw [normSq_a]
    have := rat_mul_self_nonneg x.a; have := rat_mul_self_nonneg x.b
    have := rat_mul_self_nonneg x.c; have := rat_mul_self_nonneg x.d
    grind
  · have hp := rat_mul_self_nonneg (x.a * x.a - x.c * x.c + 2 * x.b * x.d)
    have hq := rat_mul_self_nonneg (2 * x.a * x.c - x.b * x.b + x.d * x.d)
    have key : (normSq x).a * (normSq x).a - 2 * ((normSq x).b * (normSq x).b) =
        (x.a * x.a - x.c * x.c + 2 * x.b * x.d) * (x.a * x.a - x.c * x.c + 2 * x.b * x.d) +
        (2 * x.a * x.c - x.b * x.b + x.d * x.d) * (2 * x.a * x.c - x.b * x.b + x.d * x.d) := by
      simp [normSq]; grind
    grind

/-- `|x|² = 0` iff `x = 0`. -/
theorem normSq_eq_zero_iff (x : QOmega) : normSq x = 0 ↔ x = 0 := by
  constructor
  · intro h
    have ha := congrArg QOmega.a h
    rw [normSq_a] at ha
    simp at ha
    have h1 := rat_mul_self_nonneg x.a; have h2 := rat_mul_self_nonneg x.b
    have h3 := rat_mul_self_nonneg x.c; have h4 := rat_mul_self_nonneg x.d
    have ea : x.a * x.a = 0 := by grind
    have eb : x.b * x.b = 0 := by grind
    have ec : x.c * x.c = 0 := by grind
    have ed : x.d * x.d = 0 := by grind
    ext <;> simp <;> grind
  · rintro rfl; decide +kernel

end QOmega

end Qif
