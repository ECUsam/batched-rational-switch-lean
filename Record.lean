import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Ring.GeomSum

/-!
# Coding the public input and the variable-length prover record

Root order is generation order. Once this tuple and the independent coins
are fixed, any prescribed sorting is deterministic. Bit strings retain their
length; no prefix-free assumption is used.
-/

namespace R6

/-- A digest and eighteen base-field coordinates (two anchors and one answer). -/
abbrev Public (K p : ℕ) := Fin K → Fin (2^256) × (Fin 18 → Fin p)

/-- All bit strings of length at most L, including framing and choices. -/
abbrev Script (L : ℕ) := Σ j : Fin (L+1), Fin j.val → Bool

theorem publicCard (K : ℕ) {p : ℕ} (hp : p ≤ 2^31) :
    Fintype.card (Public K p) ≤ 2^(814*K) := by
  simp only [Public, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin]
  rw [pow_mul]
  apply Nat.pow_le_pow_left
  calc
    2^256 * p^18 ≤ 2^256 * (2^31)^18 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hp _)
    _ = 2^814 := by rw [← pow_mul, ← pow_add]

theorem scriptCard (L : ℕ) : Fintype.card (Script L) + 1 = 2^(L+1) := by
  simp only [Script, Fintype.card_sigma, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  rw [Fin.sum_univ_eq_sum_range (fun j => (2:ℕ)^j)]
  simpa only [one_add_one_eq_two, mul_one] using geom_sum_mul_add (1 : ℕ) (L+1)

/-- A fixed-size index for a replay, without discarding its actual length. -/
noncomputable def recordCode (K L : ℕ) {p : ℕ} (hp : p ≤ 2^31) :
    (Public K p × Script L) ↪ Fin (2^(814*K+L+1)) := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  rw [Fintype.card_prod, Fintype.card_fin, Nat.add_assoc, pow_add]
  exact Nat.mul_le_mul (publicCard K hp) ((Nat.le_succ _).trans (scriptCard L).le)

end R6