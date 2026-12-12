/-!
# Exact scalars: the generic interface

All of the linear algebra and every semantic theorem is stated over an arbitrary `K` with a
`Scalar` structure (a commutative ring with an involutive conjugation and a `ℚ`-algebra map),
optionally with a primitive eighth root of unity (`CliffordT`).  The executable instance is
`QOmega = ℚ(ζ₈)` (`Qif/Algebra/QOmega.lean`).  See `docs/architecture-plan.md` §3.3.
-/

namespace Qif

/-- Exact scalars: a commutative ring with an involution `star` (complex conjugation)
and a ring map from `ℚ`. -/
class Scalar (K : Type) extends Lean.Grind.CommRing K where
  /-- Complex conjugation. -/
  star : K → K
  star_star : ∀ a, star (star a) = a
  star_add : ∀ a b, star (a + b) = star a + star b
  star_mul : ∀ a b, star (a * b) = star a * star b
  star_one : star 1 = 1
  /-- The structure map `ℚ → K`. -/
  ofRat : Rat → K
  ofRat_add : ∀ p q, ofRat (p + q) = ofRat p + ofRat q
  ofRat_mul : ∀ p q, ofRat (p * q) = ofRat p * ofRat q
  ofRat_one : ofRat 1 = 1
  ofRat_zero : ofRat 0 = 0
  star_ofRat : ∀ q, star (ofRat q) = ofRat q

/-- A primitive eighth root of unity `ω = e^{iπ/4}` compatible with conjugation.
Every Clifford+T gate matrix has entries in `ℤ[ω, 1/2]`. -/
class CliffordT (K : Type) [Scalar K] where
  ω : K
  ω_pow4 : ω ^ 4 = -1
  star_ω : Scalar.star ω = -(ω ^ 3)

export Scalar (star ofRat)

section Generic
variable {K : Type} [Scalar K]

open Scalar

@[simp] theorem star_star' (a : K) : star (star a) = a := Scalar.star_star a
@[simp] theorem star_one' : star (1 : K) = 1 := Scalar.star_one

theorem star_add' (a b : K) : star (a + b) = star a + star b := Scalar.star_add a b
theorem star_mul' (a b : K) : star (a * b) = star a * star b := Scalar.star_mul a b

@[simp] theorem star_zero : star (0 : K) = 0 := by
  have h := Scalar.star_add (0 : K) 0
  have e : (0 : K) + 0 = 0 := by grind
  rw [e] at h
  grind

@[simp] theorem star_neg (a : K) : star (-a) = -star a := by
  have h := Scalar.star_add (-a) a
  have e : -a + a = 0 := by grind
  rw [e, star_zero] at h
  grind

theorem star_sub (a b : K) : star (a - b) = star a - star b := by
  have e : a - b = a + -b := by grind
  rw [e, star_add', star_neg]
  grind

theorem star_pow (a : K) (n : Nat) : star (a ^ n) = star a ^ n := by
  induction n with
  | zero =>
    rw [Lean.Grind.Semiring.pow_zero, Lean.Grind.Semiring.pow_zero, star_one']
  | succ n ih =>
    rw [Lean.Grind.Semiring.pow_succ, Lean.Grind.Semiring.pow_succ, star_mul', ih]

theorem ofRat_two : ofRat (2 : Rat) = (2 : K) := by
  have h := Scalar.ofRat_add (K := K) 1 1
  have e : (1 : Rat) + 1 = 2 := by decide +kernel
  rw [e, Scalar.ofRat_one] at h
  rw [h]
  grind

/-- `1/2 ∈ K`. -/
def half : K := ofRat (1 / 2)

theorem two_mul_half : (2 : K) * half = 1 := by
  unfold half
  rw [← ofRat_two, ← Scalar.ofRat_mul]
  have e : (2 : Rat) * (1 / 2) = 1 := by decide +kernel
  rw [e, Scalar.ofRat_one]

@[simp] theorem star_half : star (half : K) = half := Scalar.star_ofRat _

end Generic

namespace CliffordT
variable {K : Type} [Scalar K] [CliffordT K]

/-- The imaginary unit `i = ω²`. -/
def iu : K := ω ^ 2
/-- `√2 = ω − ω³`. -/
def sqrt2 : K := ω - ω ^ 3
/-- `1/√2 = √2 / 2`. -/
def invSqrt2 : K := sqrt2 * half

theorem ω_mul_star_ω : (ω : K) * star ω = 1 := by
  rw [star_ω]; have := ω_pow4 (K := K); grind

theorem star_ω_mul_ω : star (ω : K) * ω = 1 := by
  rw [star_ω]; have := ω_pow4 (K := K); grind

theorem iu_mul_iu : (iu : K) * iu = -1 := by
  unfold iu; have := ω_pow4 (K := K); grind

@[simp] theorem star_iu : star (iu : K) = -iu := by
  unfold iu; rw [star_pow, star_ω]; have := ω_pow4 (K := K); grind

@[simp] theorem star_sqrt2 : star (sqrt2 : K) = sqrt2 := by
  unfold sqrt2; rw [star_sub, star_pow, star_ω]; have := ω_pow4 (K := K); grind

theorem sqrt2_mul_sqrt2 : (sqrt2 : K) * sqrt2 = 2 := by
  unfold sqrt2; have := ω_pow4 (K := K); grind

@[simp] theorem star_invSqrt2 : star (invSqrt2 : K) = invSqrt2 := by
  unfold invSqrt2; rw [star_mul', star_sqrt2, star_half]

theorem invSqrt2_mul_invSqrt2 : (invSqrt2 : K) * invSqrt2 = half := by
  unfold invSqrt2
  have h1 := sqrt2_mul_sqrt2 (K := K)
  have h2 := two_mul_half (K := K)
  grind

theorem invSqrt2_sq_two : (invSqrt2 : K) * invSqrt2 * 2 = 1 := by
  rw [invSqrt2_mul_invSqrt2]; have := two_mul_half (K := K); grind

@[simp] theorem star_ω_pow (n : Nat) : star ((ω : K) ^ n) = star ω ^ n := star_pow _ _

end CliffordT

end Qif
