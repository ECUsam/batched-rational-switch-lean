import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# A common affine lower bound for all counts

The rational number ρ is the value of the lower bound at the target s.
The event A may depend on every count and score. All expectations use the
original finite sample space, without conditioning on A.
-/

namespace Batched.Hyper

open Finset
open scoped BigOperators

variable {Ω I : Type*} [Fintype I] {k : ℕ} {ρ s c ε : ℚ}

def total (k : ℕ) (v : I → Ω → ℕ) (ω : Ω) : ℚ :=
  ∑ i, ((min (v i ω) k : ℕ) : ℚ)

/-- A sample short of the target costs at least mρ in aggregate. -/
theorem short_cost (v : I → Ω → ℕ) (f : I → Ω → ℚ) (ω : Ω)
    (hc : 0 ≤ c)
    (line : ∀ i, ρ + c * (s - ((min (v i ω) k : ℕ) : ℚ)) ≤ f i ω)
    (short : total k v ω < Fintype.card I * s) :
    Fintype.card I * ρ ≤ ∑ i, f i ω := by
  calc
    _ ≤ Fintype.card I * ρ + c * (Fintype.card I * s - total k v ω) :=
      le_add_of_nonneg_right (mul_nonneg hc (sub_nonneg.2 short.le))
    _ = ∑ i, (ρ + c * (s - ((min (v i ω) k : ℕ) : ℚ))) := by
      rw [sum_add_distrib, ← mul_sum, sum_sub_distrib]
      simp only [sum_const, card_univ, nsmul_eq_mul, total]
    _ ≤ _ := sum_le_sum fun i _ => line i

variable [Fintype Ω] [Nonempty I]

/-- The total budget on A suffices. No marginal or independence hypothesis
is needed, and scores outside A are unconstrained. -/
theorem accepted_coverage (A : Ω → Prop) [DecidablePred A]
    (v : I → Ω → ℕ) (f : I → Ω → ℚ)
    (hρ : 0 < ρ) (hc : 0 ≤ c)
    (nonneg : ∀ ω, A ω → ∀ i, 0 ≤ f i ω)
    (line : ∀ ω, A ω → ∀ i, ρ + c * (s - ((min (v i ω) k : ℕ) : ℚ)) ≤ f i ω)
    (budget : (𝔼 ω, if A ω then ∑ i, f i ω else 0) ≤ Fintype.card I * ε) :
    (𝔼 ω, if A ω then (1 : ℚ) else 0) - ε / ρ ≤
      𝔼 ω, if A ω ∧ Fintype.card I * s ≤ total k v ω then (1 : ℚ) else 0 := by
  have hm : (0 : ℚ) < Fintype.card I := Nat.cast_pos.2 Fintype.card_pos
  rw [sub_le_comm, le_div_iff₀ hρ]
  apply (mul_le_mul_iff_right₀ hm).mp
  apply le_trans _ budget
  rw [← expect_sub_distrib, expect_mul, mul_expect]
  apply expect_le_expect
  intro ω _
  by_cases ha : A ω
  · by_cases ht : Fintype.card I * s ≤ total k v ω
    · simp only [ha, ht, true_and, ite_true, sub_self, zero_mul, mul_zero]
      exact sum_nonneg fun i _ => nonneg ω ha i
    · simp only [ha, ht, true_and, ite_true, ite_false, sub_zero, one_mul]
      exact short_cost v f ω hc (line ω ha) (lt_of_not_ge ht)
  · simp [ha]

end Batched.Hyper
