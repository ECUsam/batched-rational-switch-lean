import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Linarith

/-!
# Exact retention probabilities and the capped support line

The label set is fixed before choosing the independent uniform subset.
The support line follows from a factor-two decrease, so it remains valid even
when the cap is above the number of retained labels.
-/

open Finset
open scoped BigOperators
namespace R6

def rho (n r d : ℕ) : ℚ := (r.choose d : ℚ) / (n.choose d : ℚ)

theorem rho_nonneg (n r d : ℕ) : 0 ≤ rho n r d :=
  div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)

theorem rho_pos {n r s : ℕ} (hr : r ≤ n) (hs : s ≤ r) : 0 < rho n r s :=
  div_pos (Nat.cast_pos.mpr (Nat.choose_pos hs))
    (Nat.cast_pos.mpr (Nat.choose_pos (hs.trans hr)))

/-- Exactly the probability that every distinct visited label lies in the retained set. -/
theorem retain_prob {n r : ℕ} (hr : r ≤ n) (D : Finset (Fin n)) :
    (𝔼 J ∈ (Finset.univ : Finset (Fin n)).powersetCard r,
       if D ⊆ J then (1 : ℚ) else 0) = rho n r D.card := by
  rw [Finset.expect_eq_sum_div_card, ← Finset.sum_filter, sum_const, nsmul_eq_mul,
    mul_one, card_powersetCard, card_univ, Fintype.card_fin]
  by_cases h : D.card ≤ r
  · rw [card_filter_powersetCard_subset D univ r (subset_univ D) h, card_univ, Fintype.card_fin]
    unfold rho
    rw [div_eq_div_iff (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero hr))
      (Nat.cast_ne_zero.mpr (Nat.choose_ne_zero (h.trans hr))), mul_comm, mul_comm (r.choose D.card : ℚ)]
    exact_mod_cast (Nat.choose_mul (n := n) h).symm
  · have e : ((univ : Finset (Fin n)).powersetCard r).filter (D ⊆ ·) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro J hJ
      obtain ⟨hj, hs⟩ := mem_filter.mp hJ
      exact h ((card_le_card hs).trans (mem_powersetCard.mp hj).2.le)
    simp [e, rho, Nat.choose_eq_zero_of_lt (not_le.mp h)]

private theorem half_step {n r : ℕ} (hr : 2 * r ≤ n) (d : ℕ) :
    2 * rho n r (d+1) ≤ rho n r d := by
  by_cases h : d < r
  · have dn : d+1 ≤ n := by omega
    have aux : 2 * r.choose (d+1) * n.choose d ≤ r.choose d * n.choose (d+1) := by
      apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos d)
      calc
        _ = r.choose d * n.choose d * (2 * (r - d)) := by
          rw [mul_right_comm (2 * _), mul_assoc 2, Nat.choose_succ_right_eq]
          ring
        _ ≤ r.choose d * n.choose d * (n - d) :=
          Nat.mul_le_mul_left _ (by omega)
        _ = _ := by
          rw [mul_assoc (r.choose d) (n.choose (d+1)), Nat.choose_succ_right_eq, mul_assoc]
    unfold rho
    rw [← mul_div_assoc, div_le_div_iff₀ (Nat.cast_pos.mpr (Nat.choose_pos dn))
      (Nat.cast_pos.mpr (Nat.choose_pos (show d ≤ n by omega)))]
    exact_mod_cast aux
  · have z : rho n r (d+1) = 0 := by
      simp [rho, Nat.choose_eq_zero_of_lt (show r < d+1 by omega)]
    rw [z, mul_zero]
    exact rho_nonneg _ _ _

private theorem back_line {n r d s : ℕ} (hr : 2 * r ≤ n) (hd : d ≤ s) :
    rho n r s + rho n r s * ((s : ℚ) - d) ≤ rho n r d := by
  induction s, hd using Nat.le_induction with
  | base => simp
  | succ i hi ih =>
    have a := half_step hr i
    have b := rho_nonneg n r (i+1)
    have h : (d : ℚ) ≤ i := Nat.cast_le.mpr hi
    have c := mul_le_mul_of_nonneg_right (show rho n r (i+1) ≤ rho n r i by linarith)
      (sub_nonneg.mpr h)
    rw [Nat.cast_succ]
    linarith

/-- The affine lower support used in the joint coverage argument. -/
theorem supportLine {n r s k : ℕ} (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k) :
    ∃ c : ℚ, 0 ≤ c ∧ ∀ d : ℕ,
      rho n r s + c * ((s : ℚ) - ((min d k : ℕ) : ℚ)) ≤ rho n r d := by
  have a := half_step hr s
  have b := rho_pos (show r ≤ n by omega) hs
  have c := rho_nonneg n r (s+1)
  have hp : 0 ≤ rho n r s - rho n r (s+1) := by linarith
  refine ⟨rho n r s - rho n r (s+1), hp, ?_⟩
  intro d
  by_cases hd : d ≤ s
  · rw [min_eq_left (show d ≤ k by omega)]
    refine le_trans ?_ (back_line hr hd)
    exact add_le_add_right (mul_le_mul_of_nonneg_right (sub_le_self _ c)
      (sub_nonneg.mpr (Nat.cast_le.mpr hd))) _
  by_cases he : d = s+1
  · subst d
    rw [min_eq_left (show s+1 ≤ k by omega), Nat.cast_add, Nat.cast_one]
    linarith
  · have hs' : (s : ℚ) + 2 ≤ ((min d k : ℕ) : ℚ) := by
      exact_mod_cast (show s+2 ≤ min d k by omega)
    have hx := mul_le_mul_of_nonneg_left
      (show (s : ℚ) - (min d k : ℕ) ≤ -2 by linarith) hp
    linarith [rho_nonneg n r d]

end R6