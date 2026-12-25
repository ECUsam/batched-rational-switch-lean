import Arms
import Mathlib.GroupTheory.Index
import Mathlib.Data.Fintype.BigOperators

/-!
# Size and atom bound for a retained band with two anchors

Fix the public coefficients, the r retained evaluations, and a pair of
attainable affine anchor values. The constant terms disappear on fixing a
representative x. No rank assumption on the two anchors is needed.

The product decomposition in FiberSampling is a finite sampling interface:
the first projection is uniform on the whole fiber, while the private tape
is free. Distinct points of the fiber must encode distinct sample messages.
-/

namespace R6

open Finset
open scoped BigOperators

/-- Translate the kernel into any nonempty affine fiber. -/
def translateFiber {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (x : X) : f.ker ≃ {z : X // f z = f x} where
  toFun a := ⟨a.val + x, by rw [map_add, AddMonoidHom.mem_ker.mp a.property, zero_add]⟩
  invFun z := ⟨z.val - x, by rw [AddMonoidHom.mem_ker, map_sub, z.property, sub_self]⟩
  left_inv a := Subtype.ext (add_sub_cancel_right a.val x)
  right_inv z := Subtype.ext (sub_add_cancel z.val x)

/-- Eight quadratic-extension rows, two six-coordinate anchors and r = k-2.
The output may be padded and the additive observation need not be onto. -/
theorem fiberSize {X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Finite X] [Finite Y] {p k r : ℕ} (hp : 0 < p) (hr : r+2 = k)
    (hx : Nat.card X = p^(16*k)) (hy : Nat.card Y ≤ p^(16*r+12))
    (f : X →+ Y) (x : X) :
    p^20 ≤ Nat.card {z : X // f z = f x} := by
  rw [← Nat.card_congr (translateFiber f x)]
  have hrg : Nat.card f.range ≤ Nat.card Y :=
    Nat.card_le_card_of_injective (fun a : f.range => a.val) Subtype.val_injective
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hp (16*r+12))
  calc
    p^20 * p^(16*r+12) = p^(16*k) := by
      rw [← pow_add, show 20 + (16*r+12) = 16*k by omega]
    _ = Nat.card f.ker * Nat.card f.range := by
      rw [AddSubgroup.card_ker_mul_card_range, hx]
    _ ≤ _ := Nat.mul_le_mul_left _ (hrg.trans hy)

/-- Uniform fiber sampler, allowing spare independent tape. -/
structure FiberSampling (p : ℕ) {W Z : Type} [Fintype W] (sample : W → Z) where
  X : Type
  Y : Type
  Tape : Type
  [xGroup : AddCommGroup X]
  [yGroup : AddCommGroup Y]
  [finX : Fintype X]
  [finY : Fintype Y]
  [finTape : Fintype Tape]
  [decY : DecidableEq Y]
  k : ℕ
  r : ℕ
  positive : 0 < p
  gap : r+2 = k
  domain : Nat.card X = p^(16*k)
  codomain : Nat.card Y ≤ p^(16*r+12)
  observe : X →+ Y
  x : X
  draws : W ≃ {z : X // observe z = observe x} × Tape
  separate : ∀ w v, sample w = sample v → (draws w).1 = (draws v).1

attribute [instance] FiberSampling.xGroup FiberSampling.yGroup FiberSampling.finX
    FiberSampling.finY FiberSampling.finTape FiberSampling.decY

private theorem firstAtom {A T : Type} [Fintype A] [Fintype T] [Nonempty T] (a : A) :
    (𝔼 z : A × T, armFlag (a = z.1)) = 1 / (Fintype.card A : ℚ) := by
  classical
  have h : (Fintype.card T : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Fintype.expect_eq_sum_div_card, Fintype.card_prod, Nat.cast_mul, Fintype.sum_prod_type]
  change (∑ x : A, ∑ _ : T, armFlag (a = x)) / _ = _
  rw [Finset.sum_comm]
  have h1 : (∑ x : A, armFlag (a = x)) = 1 := by simp [armFlag]
  simp only [h1, sum_const, card_univ, nsmul_eq_mul, mul_one, div_mul_cancel_right₀ h, one_div]

/-- Directly discharges the fiber field of a two-run binding experiment. -/
theorem FiberSampling.bound {p : ℕ} {W Z : Type} [Fintype W] {sample : W → Z}
    (d : FiberSampling p sample) (w : W) :
    (𝔼 v, armFlag (sample w = sample v)) ≤ 1 / (p : ℚ)^20 := by
  let A := {z : d.X // d.observe z = d.observe d.x}
  have size : p^20 ≤ Fintype.card A := by
    rw [← Nat.card_eq_fintype_card]
    exact fiberSize d.positive d.gap d.domain d.codomain d.observe d.x
  have : Nonempty d.Tape := ⟨(d.draws w).2⟩
  calc
    _ ≤ (𝔼 v, armFlag ((d.draws w).1 = (d.draws v).1)) := by
      apply expect_le_expect
      intro v _
      by_cases he : sample w = sample v
      · simp [armFlag, he, d.separate w v he]
      · simp only [armFlag, he, ite_false]
        split <;> simp
    _ = (𝔼 z : A × d.Tape, armFlag ((d.draws w).1 = z.1)) :=
      Fintype.expect_equiv d.draws _ _ (fun _ => rfl)
    _ = 1 / (Fintype.card A : ℚ) := firstAtom (d.draws w).1
    _ ≤ _ := div_le_div_of_nonneg_left zero_le_one (pow_pos (Nat.cast_pos.mpr d.positive) _)
      (by exact_mod_cast size)

end R6