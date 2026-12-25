import Retain

/-! R6 finite instantiation. All comparisons are rational and kernel-checked. -/

namespace R6

def delta (K n p : ℕ) : ℚ :=
  (2^52 + (K:ℚ)*(5*n+1))^2/2^256 + n*(K.choose 2 : ℚ)/(p:ℚ)^16

def eS : ℚ := (50009 : ℚ)/100000 * 2^40/2^128
def eB : ℚ := 2*eS
def eCap : ℚ := 6/10^14

set_option maxRecDepth 4000
set_option maxHeartbeats 1000000

/-- The two-run budget uses both arms and the two unconditional collision terms. -/
theorem capB {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    eB + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 ≤ eCap^2 := by
  rcases hp with rfl | rfl <;> decide +kernel

/-- A conservative positive mass in the first-snapshot case. -/
theorem massS {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    (7:ℚ)/20 ≤ (1-1/100-delta 128 131072 p) - eS / rho 131072 42199 54 := by
  unfold delta rho
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  rcases hp with rfl | rfl <;> decide +kernel

/-- A conservative positive mass in the two-run case. -/
theorem massB {p : ℕ} (hp : p = 2013265921 ∨ p = 2130706433) :
    (7:ℚ)/10 ≤ (1-1/100-delta 128 131072 p) - eCap / rho 131072 16382 14 := by
  unfold delta rho
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  rcases hp with rfl | rfl <;> decide +kernel

end R6