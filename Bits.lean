import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Nat.Choose.Basic

/-!
# Exact conversion from replay probability to communication length

The public record costs at most 814 bits per root. Short records including
their framing have fewer than 2^(L+1) possibilities. The extra bit is retained
throughout. The strict comparison is at d-1 so no real logarithms or rounding
assumptions enter the bound.
-/

namespace R6

variable {K L V S p d : ℕ} {μ : ℚ}

/-- A strict comparison at the immediately preceding bit count suffices. -/
theorem bitBound (hp : 0 < p)
    (maxProb : μ ≤ (2:ℚ)^(814*K+L+1) * (V.choose S:ℚ) * (K:ℚ)^S *
      (1 / (p:ℚ)^(16*S)))
    (cut : (2:ℚ)^(814*K+(d-1)+1) * (V.choose S:ℚ) * (K:ℚ)^S <
      μ * (p:ℚ)^(16*S)) :
    d ≤ L := by
  rw [mul_one_div, le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hp) _)] at maxProb
  by_contra h
  have hn : 814*K+L+1 ≤ 814*K+(d-1)+1 := by omega
  have htwo : (1 : ℚ) ≤ 2 := one_le_two
  apply (not_lt_of_ge (le_trans maxProb _)) cut
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ htwo hn) (Nat.cast_nonneg _))
    (pow_nonneg (Nat.cast_nonneg _) _)

/-- Natural-number certificate for a rational lower approximation to the mass. -/
theorem bitBoundNat {a b : ℕ} (hp : 0 < p)
    (maxProb : μ ≤ (2:ℚ)^(814*K+L+1) * (V.choose S:ℚ) * (K:ℚ)^S *
      (1 / (p:ℚ)^(16*S)))
    (hb : 0 < b) (mass : (a : ℚ)/b ≤ μ)
    (cut : 2^(814*K+(d-1)+1) * V.choose S * K^S * b < a * p^(16*S)) :
    d ≤ L := by
  apply bitBound hp maxProb
  refine lt_of_lt_of_le ?_ (mul_le_mul_of_nonneg_right mass (pow_nonneg (Nat.cast_nonneg _) _))
  rw [div_mul_eq_mul_div, lt_div_iff₀ (Nat.cast_pos.mpr hb)]
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using
    (Nat.cast_lt (α := ℚ)).mpr cut

/-- A numerically inexpensive sufficient condition using the factorial
times binomial identity, avoiding recursion on the huge public query cap V. -/
theorem bitBoundFact {a b : ℕ} (hp : 0 < p)
    (maxProb : μ ≤ (2:ℚ)^(814*K+L+1) * (V.choose S:ℚ) * (K:ℚ)^S *
      (1 / (p:ℚ)^(16*S)))
    (hb : 0 < b) (mass : (a : ℚ)/b ≤ μ)
    (cut : 2^(814*K+(d-1)+1) * V^S * K^S * b <
      a * p^(16*S) * Nat.factorialBinarySplitting S) :
    d ≤ L := by
  apply bitBoundNat hp maxProb hb mass
  apply (Nat.mul_lt_mul_right (Nat.factorial_pos S)).mp
  rw [← Nat.factorial_eq_factorialBinarySplitting] at cut
  refine lt_of_le_of_lt ?_ cut
  have h : S.factorial * V.choose S ≤ V^S := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    exact Nat.descFactorial_le_pow V S
  rw [Nat.mul_right_comm _ b, Nat.mul_right_comm _ (K^S),
      Nat.mul_assoc _ (V.choose S), Nat.mul_comm (V.choose S)]
  exact Nat.mul_le_mul_right b (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h))

/-- A whole-byte allocation cannot evade the bit lower bound. -/
theorem byteBound {B : ℕ} (bits : d ≤ L) (capacity : L ≤ 8*B) : (d+7)/8 ≤ B := by
  omega

end R6