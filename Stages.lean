import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# Revealing the four bands

For fixed oracle, tape, candidate, and selected query positions, a band
is revealed *after* its position count is assigned. Counts may depend on
every earlier band. The event being counted can include unambiguity, but
the distribution of the four independent draws is not conditioned on it.
-/

namespace R6
open Finset
open scoped BigOperators Classical

variable {X : Type*} [Fintype X]

private lemma stepWeight {a : ℕ} {q c : ℚ} {P : X → Prop} {f : X → ℚ}
    (hc : 0 ≤ c) (hP : (𝔼 x, if P x then (1 : ℚ) else 0) * q^a ≤ 1)
    (later : ∀ x, f x ≤ ((if P x then (1 : ℚ) else 0) * q^a) * c) :
    (𝔼 x, f x) ≤ c := by
  refine le_trans (expect_le_expect (g := fun x => ((if P x then (1 : ℚ) else 0) *
    q^a) * c) (fun x _ => later x)) ?_
  rw [← expect_mul, ← expect_mul]
  exact mul_le_of_le_one_left hc hP

private lemma weight_nonneg {q : ℚ} (hq : 1 ≤ q) (a : ℕ) (P : Prop) :
    0 ≤ (if P then (1 : ℚ) else 0) * q^a :=
  mul_nonneg (by split <;> simp) (pow_nonneg (zero_le_one.trans hq) _)

/-- Four predictable allocation counts. Each local hypothesis is an
unconditional expectation over one new independent band at a fixed prefix.
The final event need only imply successful checks and exhaustion of S. -/
theorem fourBands [Nonempty X] {q : ℚ} {S : ℕ}
    (a0 : ℕ) (a1 : X → ℕ) (a2 : X → X → ℕ) (a3 : X → X → X → ℕ)
    (P0 : X → Prop) (P1 : X → X → Prop) (P2 : X → X → X → Prop)
    (P3 E : X → X → X → X → Prop)
    (hq : 1 ≤ q)
    (h0 : (𝔼 x, if P0 x then (1 : ℚ) else 0) * q^a0 ≤ 1)
    (h1 : ∀ x, (𝔼 y, if P1 x y then (1 : ℚ) else 0) * q^(a1 x) ≤ 1)
    (h2 : ∀ x y, (𝔼 z, if P2 x y z then (1 : ℚ) else 0) * q^(a2 x y) ≤ 1)
    (h3 : ∀ x y z, (𝔼 w, if P3 x y z w then (1 : ℚ) else 0) * q^(a3 x y z) ≤ 1)
    (hit : ∀ x y z w, E x y z w →
      P0 x ∧ P1 x y ∧ P2 x y z ∧ P3 x y z w ∧ a0 + a1 x + a2 x y + a3 x y z = S) :
    (𝔼 x, 𝔼 y, 𝔼 z, 𝔼 w, if E x y z w then (1 : ℚ) else 0) ≤ 1 / q^S := by
  rw [le_div_iff₀ (pow_pos (zero_lt_one.trans_le hq) S), expect_mul]
  refine stepWeight zero_le_one h0 ?_
  intro x
  rw [expect_mul, mul_one]
  refine stepWeight (weight_nonneg hq _ _) (h1 x) ?_
  intro y
  rw [expect_mul]
  refine stepWeight (mul_nonneg (weight_nonneg hq _ _) (weight_nonneg hq _ _)) (h2 x y) ?_
  intro z
  rw [expect_mul]
  refine stepWeight (mul_nonneg (weight_nonneg hq _ _) (mul_nonneg
    (weight_nonneg hq _ _) (weight_nonneg hq _ _))) (h3 x y z) ?_
  intro w
  by_cases h : E x y z w
  · obtain ⟨h₀,h₁,h₂,h₃,heq⟩ := hit x y z w h
    simp only [h, h₀, h₁, h₂, h₃, ite_true, one_mul, ← pow_add]
    rw [← heq, ← add_assoc, ← add_assoc]
    exact le_of_eq (congrArg (fun n => q^n) (by omega))
  · rw [ite_eq_right h, zero_mul]
    exact mul_nonneg (weight_nonneg hq _ _) (mul_nonneg (weight_nonneg hq _ _)
      (mul_nonneg (weight_nonneg hq _ _) (weight_nonneg hq _ _)))


/-- A restricted evaluation with equipotent fibres. `D` is chosen using earlier
bands only; it may be empty. The proof sums over all possible target words. -/
theorem bandFiber [Nonempty X] {C B : Type*} [Fintype B]
    (D : Finset C) (f : C → B) (enc : X → C → B)
    (shift : ∀ y : ↥D → B, ∃ e : X ≃ X, ∀ x,
       (∀ c ∈ D, enc x c = f c) ↔ ∀ c : ↥D, enc (e x) c = y c) :
    (𝔼 x, if ∀ c ∈ D, enc x c = f c then (1 : ℚ) else 0) *
      (Fintype.card B : ℚ)^D.card ≤ 1 := by
  let val (x : X) (c : ↥D) := enc x c
  let p := (𝔼 x, if ∀ c ∈ D, enc x c = f c then (1 : ℚ) else 0)
  have eqOne (y : ↥D → B) : p = (𝔼 x, if val x = y then (1 : ℚ) else 0) := by
    obtain ⟨e,he⟩ := shift y
    apply Fintype.expect_equiv e
    intro x
    have iff : (∀ c ∈ D, enc x c = f c) ↔ val (e x) = y :=
      (he x).trans funext_iff.symm
    simp only [iff]
  calc
    _ = ∑ _ : ↥D → B, p := by
      rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_coe, nsmul_eq_mul,
        Nat.cast_pow, mul_comm]
    _ = ∑ y : ↥D → B, 𝔼 x, if val x = y then (1 : ℚ) else 0 :=
      sum_congr rfl fun y _ => eqOne y
    _ = 1 := by
      rw [← expect_sum_comm]
      simp only [Fintype.sum_ite_eq, Fintype.expect_one]
    _ ≤ 1 := le_rfl

/-- Additivity and interpolation on the selected coordinates construct
the permutation in `bandFiber` by translation of the fresh message. -/
theorem bandShift {A C B : Type*} [AddCommGroup A] [AddCommGroup B]
    (D : Finset C) (f : C → B) (enc : A → C → B)
    (add : ∀ x y c, enc (x + y) c = enc x c + enc y c)
    (onto : ∀ y : ↥D → B, ∃ z, ∀ c : ↥D, enc z c = y c) :
    ∀ y : ↥D → B, ∃ e : A ≃ A, ∀ x,
       (∀ c ∈ D, enc x c = f c) ↔ ∀ c : ↥D, enc (e x) c = y c := by
  intro y
  obtain ⟨z,hz⟩ := onto (fun c => y c - f c)
  refine ⟨Equiv.addLeft z, ?_⟩
  intro x
  constructor
  · intro h c
    change enc (z + x) c = y c
    rw [add, hz c, h c c.property, sub_add_cancel]
  · intro h c hc
    have ht := h ⟨c,hc⟩
    change enc (z + x) c = y ⟨c,hc⟩ at ht
    rw [add] at ht
    apply (add_right_inj (enc z c)).mp
    rw [ht, show enc z c = y ⟨c,hc⟩ - f c from hz ⟨c,hc⟩, sub_add_cancel]

end R6