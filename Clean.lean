import Arms
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.BigOperators

/-!
# Cost of the first ambiguity in the honest construction

There is no conditioning on successful construction.  The two witness families
are an ordered pair of slots of the setup/tree computation and a label together
with an unordered pair of roots. Unused slots may always denote false events.
-/

namespace R6

open Finset
open scoped BigOperators

/-- A local collision estimate from exposing a single uniform coordinate.
The coordinate and the reordering may be different for every comparison.
The exceptional event may be a proper subset, for example due to an earlier stop. -/
theorem freshTarget {Ω H : Type} [Fintype Ω] [Fintype H] [Nonempty H]
    {m : ℕ} (E : Ω → Prop) (split : Ω ≃ H × Fin m) (target : H → Fin m)
    (hit : ∀ w, E w → (split w).2 = target (split w).1) :
    (𝔼 w, armFlag (E w)) ≤ 1 / (m : ℚ) := by
  have h : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  calc
    _ ≤ 𝔼 w, armFlag ((split w).2 = target (split w).1) := by
      apply expect_le_expect
      intro w _
      by_cases he : E w
      · simp [armFlag, he, hit w he]
      · simp only [armFlag, he, ite_false]
        split <;> simp
    _ = 𝔼 z : H × Fin m, armFlag (z.2 = target z.1) :=
      Fintype.expect_equiv split _ _ (fun _ => rfl)
    _ = _ := by
      rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul,
        Fintype.card_fin, Fintype.sum_prod_type]
      have hi : ∀ x : H, (∑ i : Fin m, armFlag (i = target x)) = 1 := by
        intro x
        rw [sum_eq_single_of_mem (target x) (mem_univ _)]
        · simp [armFlag]
        · intro i _ hi
          simp [armFlag, hi]
      change (∑ x : H, ∑ i : Fin m, armFlag (i = target x)) / _ = _
      simp only [hi, sum_const, card_univ, nsmul_eq_mul, mul_one]
      rw [mul_comm (Fintype.card H : ℚ), div_mul_cancel_right₀ h, one_div]

private theorem witness_sum {I : Type} [Fintype I] (E : I → Prop)
    (hit : ∃ i, E i) : 1 ≤ ∑ i, armFlag (E i) := by
  obtain ⟨i, hi⟩ := hit
  have nonneg (j : I) (_ : j ∈ (univ : Finset I)) : 0 ≤ armFlag (E j) := by
    unfold armFlag
    split <;> simp
  calc
    1 = armFlag (E i) := by simp [armFlag, hi]
    _ ≤ _ := single_le_sum nonneg (mem_univ i)

private theorem event_total {Ω I : Type} [Fintype Ω] [Fintype I]
    (events : I → Ω → Prop) (m : ℕ)
    (bounds : ∀ i, (𝔼 w, armFlag (events i w)) ≤ 1 / (m : ℚ)) :
    (𝔼 w, ∑ i, armFlag (events i w)) ≤ Fintype.card I / (m : ℚ) := by
  rw [expect_sum_comm]
  refine le_trans (sum_le_sum fun i _ => bounds i) ?_
  simp only [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_one, le_refl]

abbrev SetupPair (K n : ℕ) :=
  Fin (2^52 + K*(5*n+1)) × Fin (2^52 + K*(5*n+1))

abbrev FirstPair (K n : ℕ) :=
  Fin n × ↥((univ : Finset (Fin K)).powersetCard 2)

/-- Evidence identifying a witness of the first failure.  The estimates are
per comparison. They can follow from different uses of freshTarget. -/
structure CleanBudget {Ω : Type} [Fintype Ω] (clean : Ω → Prop) (K n p : ℕ) where
  output : SetupPair K n → Ω → Prop
  repeated : FirstPair K n → Ω → Prop
  witness : ∀ w, ¬clean w → (∃ i, output i w) ∨ (∃ i, repeated i w)
  output_prob : ∀ i, (𝔼 w, armFlag (output i w)) ≤ 1 / ((2^256 : ℕ) : ℚ)
  repeated_prob : ∀ i, (𝔼 w, armFlag (repeated i w)) ≤ 1 / ((p^16 : ℕ) : ℚ)

/-- Honest-prefix accounting with no independence across pairs. -/
theorem CleanBudget.bound {Ω : Type} [Fintype Ω] {clean : Ω → Prop} [DecidablePred clean]
    {K n p : ℕ} (d : CleanBudget clean K n p) :
    (𝔼 w, if ¬clean w then (1:ℚ) else 0) ≤
      (2^52 + (K:ℚ)*(5*n+1))^2/2^256 + n*(K.choose 2:ℚ)/(p:ℚ)^16 := by
  have sizeSetup : Fintype.card (SetupPair K n) = (2^52 + K*(5*n+1))^2 := by
    rw [Fintype.card_prod, Fintype.card_fin, sq]
  have sizeFirst : Fintype.card (FirstPair K n) = n * K.choose 2 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe,
      card_powersetCard, card_univ, Fintype.card_fin]
  calc
    _ ≤ 𝔼 w, ((∑ i, armFlag (d.output i w)) + (∑ i, armFlag (d.repeated i w))) := by
      apply expect_le_expect
      intro w _
      have nn {I : Type} [Fintype I] (E : I → Prop) : 0 ≤ ∑ i, armFlag (E i) := by
        apply sum_nonneg
        intro i _
        unfold armFlag
        split <;> simp
      have first := nn (fun i => d.output i w)
      have second := nn (fun i => d.repeated i w)
      split
      · next h =>
          rcases d.witness w h with ho | hr
          · exact (witness_sum _ ho).trans (le_add_of_nonneg_right second)
          · exact (witness_sum _ hr).trans (le_add_of_nonneg_left first)
      · exact add_nonneg first second
    _ ≤ _ := by
      rw [expect_add_distrib]
      have a := event_total d.output _ d.output_prob
      have b := event_total d.repeated _ d.repeated_prob
      rw [sizeSetup] at a
      rw [sizeFirst] at b
      simpa only [Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat,
        Nat.cast_one] using add_le_add a b

end R6