import Bits

/-!
# Fixed integer cuts for R6

The input is the rational replay inequality and a certified lower bound on
the unconditioned coverage mass. We use 7/20 for the snapshot case, 7/10
for the binding case. No oracle experiment is decided by computation.
Only four closed natural-number comparisons use kernel reduction.
-/

namespace R6
set_option exponentiation.threshold 16000000
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

variable {L : ℕ} {μ : ℚ}

theorem babyS
    (maxProb : μ ≤ (2:ℚ)^(814*128+L+1) * (((2^40:ℕ).choose 27648):ℚ) *
      (128:ℚ)^27648 * (1 / (2013265921:ℚ)^(16*27648)))
    (mass : (7:ℚ)/20 ≤ μ) : 12636634 ≤ L := by
  refine bitBoundFact (K := 128) (V := 2^40) (S := 27648) (p := 2013265921)
    (a := 7) (b := 20) (by decide) maxProb (by decide) mass ?_
  decide +kernel

theorem babyB
    (maxProb : μ ≤ (2:ℚ)^(814*128+L+1) * (((2^40:ℕ).choose 7168):ℚ) *
      (128:ℚ)^7168 * (1 / (2013265921:ℚ)^(16*7168)))
    (mass : (7:ℚ)/10 ≤ μ) : 3185030 ≤ L := by
  refine bitBoundFact (K := 128) (V := 2^40) (S := 7168) (p := 2013265921)
    (a := 7) (b := 10) (by decide) maxProb (by decide) mass ?_
  decide +kernel

theorem koalaS
    (maxProb : μ ≤ (2:ℚ)^(814*128+L+1) * (((2^40:ℕ).choose 27648):ℚ) *
      (128:ℚ)^27648 * (1 / (2130706433:ℚ)^(16*27648)))
    (mass : (7:ℚ)/20 ≤ μ) : 12672817 ≤ L := by
  refine bitBoundFact (K := 128) (V := 2^40) (S := 27648) (p := 2130706433)
    (a := 7) (b := 20) (by decide) maxProb (by decide) mass ?_
  decide +kernel

theorem koalaB
    (maxProb : μ ≤ (2:ℚ)^(814*128+L+1) * (((2^40:ℕ).choose 7168):ℚ) *
      (128:ℚ)^7168 * (1 / (2130706433:ℚ)^(16*7168)))
    (mass : (7:ℚ)/10 ≤ μ) : 3194411 ≤ L := by
  refine bitBoundFact (K := 128) (V := 2^40) (S := 7168) (p := 2130706433)
    (a := 7) (b := 10) (by decide) maxProb (by decide) mass ?_
  decide +kernel

end R6
