import Arms
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# Point collision from multilinear interpolation

Separate unequal messages at one fixed Boolean corner. At each step condition
on all remaining point coordinates. Unless the selected endpoint already
coincides, at most one first coordinate gives the same evaluation.
-/

namespace R6

open Finset
open scoped BigOperators

noncomputable section

namespace Point

variable {E : Type} [Field E] {n : ℕ}

/-- Restrict a Boolean evaluation table to its first bit. -/
def slice (f : (Fin (n+1) → Bool) → E) (b : Bool) (t : Fin n → Bool) : E :=
  f (Fin.cons b t)

def interpolate (x y z : E) := x + z * (y - x)

/-- The multilinear extension. Coordinates are consumed high bit first. -/
def mle : (n : ℕ) → ((Fin n → Bool) → E) → (Fin n → E) → E
  | 0, f, _ => f Fin.elim0
  | n+1, f, r => interpolate (mle n (slice f false) (Fin.tail r))
    (mle n (slice f true) (Fin.tail r)) (r 0)

theorem mle_cons (f : (Fin (n+1) → Bool) → E) (x : E) (r : Fin n → E) :
    mle (n+1) f (Fin.cons x r) =
      interpolate (mle n (slice f false) r) (mle n (slice f true) r) x := by
  simp [mle]

theorem affine_unique {a b c d x y : E} (bit : Bool)
    (ne : (if bit then b else a) ≠ (if bit then d else c))
    (hx : interpolate a b x = interpolate c d x)
    (hy : interpolate a b y = interpolate c d y) : x = y := by
  have z : (x-y)*((b-a)-(d-c)) = 0 := by
    calc
      _ = (interpolate a b x - interpolate c d x) -
          (interpolate a b y - interpolate c d y) := by unfold interpolate; ring
      _ = 0 := by rw [hx, hy, sub_self, sub_self, sub_self]
  rcases mul_eq_zero.mp z with h|h
  · exact sub_eq_zero.mp h
  have hd := sub_eq_zero.mp h
  unfold interpolate at hx
  rw [hd] at hx
  have ha : a = c := add_right_cancel hx
  rw [ha] at hd
  have hb : b = d := sub_left_inj.mp hd
  exact (ne (by rw [ha, hb])).elim

variable [Fintype E]

omit [Field E] in
theorem prob_one (P : E → Prop) (h : ∀ x y, P x → P y → x = y) :
    (𝔼 x, armFlag (P x)) ≤ 1 / (Fintype.card E : ℚ) := by
  classical
  by_cases e : ∃ x, P x
  · obtain ⟨x,hx⟩ := e
    have sing : ∀ t, armFlag (P t) = if x = t then (1:ℚ) else 0 := by
      intro t
      have eq : P t ↔ x = t := ⟨fun ht => h _ _ hx ht, fun a => a ▸ hx⟩
      simp [armFlag, eq]
    simp_rw [sing]
    rw [Fintype.expect_eq_sum_div_card]
    simp
  · have no : ∀ x, ¬P x := fun x hx => e ⟨x,hx⟩
    simp only [armFlag, no, ite_false, expect_const_zero]
    exact div_nonneg zero_le_one (Nat.cast_nonneg _)

theorem affine_prob (a b c d : E) (bit : Bool) :
    (𝔼 x, armFlag (interpolate a b x = interpolate c d x)) ≤
      armFlag ((if bit then b else a) = (if bit then d else c)) + 1 / (Fintype.card E : ℚ) := by
  by_cases e : (if bit then b else a) = (if bit then d else c)
  · rw [show armFlag ((if bit then b else a) = (if bit then d else c)) = 1 by simp [armFlag,e]]
    refine le_trans ?_ (le_add_of_nonneg_right (div_nonneg zero_le_one (Nat.cast_nonneg _)))
    apply expect_le univ_nonempty
    intro x _
    by_cases h : interpolate a b x = interpolate c d x <;> simp [armFlag, h]
  · rw [show armFlag ((if bit then b else a) = (if bit then d else c)) = 0 by simp [armFlag,e],
        zero_add]
    exact prob_one _ fun _ _ hx hy => affine_unique bit e hx hy

omit [Field E] in
theorem peel (f : (Fin (n+1) → E) → ℚ) :
    (𝔼 r, f r) = 𝔼 t : Fin n → E, 𝔼 x : E, f (Fin.cons x t) := by
  rw [expect_comm]
  let e : E × (Fin n → E) ≃ (Fin (n+1) → E) := Fin.consEquiv (fun _ => E)
  have aux := Fintype.expect_equiv e (fun t => f (Fin.cons t.1 t.2)) f (fun _ => rfl)
  rw [← aux, ← univ_product_univ, expect_product]

/-- One nonmatching corner suffices. The charge for the previous point test
is added just once, regardless of the degree of the other face. -/
theorem collision (n : ℕ) (f g : (Fin n → Bool) → E) (x : Fin n → Bool)
    (ne : f x ≠ g x) :
    (𝔼 t, armFlag (mle n f t = mle n g t)) ≤ (n:ℚ) / (Fintype.card E : ℚ) := by
  induction n with
  | zero =>
    have eq : (Fin.elim0 : Fin 0 → Bool) = x := Subsingleton.elim _ _
    simp [mle, eq, armFlag, ne]
  | succ n ih =>
    have h : slice f (x 0) (Fin.tail x) ≠ slice g (x 0) (Fin.tail x) := by
      simpa only [slice, Fin.cons_self_tail] using ne
    rw [peel, Nat.cast_succ, add_div]
    calc
      _ ≤ 𝔼 t : Fin n → E, (armFlag
          (mle n (slice f (x 0)) t = mle n (slice g (x 0)) t) +
          1 / (Fintype.card E : ℚ)) := by
        apply expect_le_expect
        intro t _
        simp only [mle_cons]
        have a := affine_prob (mle n (slice f false) t) (mle n (slice f true) t)
          (mle n (slice g false) t) (mle n (slice g true) t) (x 0)
        cases hx : x 0 <;> simpa only [hx, Bool.false_eq_true, ite_false, ite_true] using a
      _ ≤ _ := by
        rw [expect_add_distrib, Fintype.expect_const]
        exact add_le_add_left (ih _ _ _ h) _

/-- Two distinct amplitudes in any injective Boolean table encoding. -/
theorem distinguish {Z : Type} (encode : Z → (Fin n → Bool) → E)
    (injective : Function.Injective encode) {x y : Z} (ne : x ≠ y) :
    (𝔼 t, armFlag (mle n (encode x) t = mle n (encode y) t)) ≤
      (n:ℚ) / (Fintype.card E : ℚ) := by
  obtain ⟨u,hu⟩ := Function.ne_iff.mp (injective.ne ne)
  exact collision _ _ _ u hu

theorem distinguish20 {Z : Type} (encode : Z → (Fin 20 → Bool) → E)
    (injective : Function.Injective encode) {x y : Z} (ne : x ≠ y) :
    (𝔼 t, armFlag (mle 20 (encode x) t = mle 20 (encode y) t)) ≤
      20 / (Fintype.card E : ℚ) := by
  simpa only [Nat.cast_ofNat] using distinguish encode injective ne

end Point
end
end R6