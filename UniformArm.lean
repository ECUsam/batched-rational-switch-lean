import FiberSize
import Point
import Mathlib.Tactic.Linarith

/-!
A dependent two-arm sampler. The first word is uniform on the entire source.
Conditional on it, the second word is uniform on its actual observational
class. Both words are sampled before the common point. No constant-rank
hypothesis and no abstract marginal-equivalence premise are needed.
-/

namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {X W U : Type}

section Classes
variable [Fintype X]

/-- Inner sampling set, including the original sample. -/
def classOf (o : X → W) (x : X) : Finset X :=
  univ.filter (fun y => o y = o x)

@[simp] theorem mem_classOf {o : X → W} {x y : X} :
    y ∈ classOf o x ↔ o y = o x := by simp [classOf]

theorem class_nonempty (o : X → W) (x : X) : (classOf o x).Nonempty :=
  ⟨x,mem_classOf.mpr rfl⟩

theorem class_eq {o : X → W} {x y : X} (hy : y ∈ classOf o x) :
    classOf o y = classOf o x := by
  ext z
  rw [mem_classOf, mem_classOf, mem_classOf.mp hy]

/-- The kernel x ↦ Uniform(classOf o x) is symmetric for every observation map,
including those with classes of different cardinalities. -/
theorem armSwap (o : X → W) (q : X → X → ℚ) :
    (𝔼 x, 𝔼 y ∈ classOf o x, q x y) =
      𝔼 y, 𝔼 x ∈ classOf o y, q x y := by
  have row (x : X) (s : X → ℚ) :
      (𝔼 y ∈ classOf o x, s y) =
      ∑ y, if o y = o x then s y / (classOf o x).card else 0 := by
    rw [expect_eq_sum_div_card, ← sum_filter]
    simp only [div_eq_mul_inv, sum_mul, classOf]
  simp_rw [row]
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, sum_comm]
  congr 1
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro x _
  by_cases e : o y = o x
  · rw [ite_eq_left e, ite_eq_left e.symm, class_eq (mem_classOf.mpr e)]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e)]

theorem armMarginal (o : X → W) (q : X → ℚ) :
    (𝔼 x, 𝔼 y ∈ classOf o x, q y) = 𝔼 x, q x := by
  rw [armSwap]
  apply expect_congr rfl
  intro x _
  exact expect_const (class_nonempty o x) _

/-- Squaring an average on a fiber and averaging the result. -/
theorem fiberSecondMoment (o : X → W) (q : X → ℚ) :
    (𝔼 x, (𝔼 y ∈ classOf o x, q y)^2) =
      𝔼 x, 𝔼 y ∈ classOf o x, q x * q y := by
  rw [← armMarginal o (fun x => 𝔼 y ∈ classOf o x, q x * q y)]
  apply expect_congr rfl
  intro x _
  rw [sq, expect_mul_expect]
  apply expect_congr rfl
  intro y hy
  rw [class_eq hy]

/-- Shared query, independent draws within each class. -/
theorem classSquare [Nonempty X] [Fintype U] [Nonempty U] (o : X → W)
    (G : X → U → Prop) :
    (𝔼 x, 𝔼 u, armFlag (G x u))^2 ≤
      𝔼 x, 𝔼 y ∈ classOf o x, 𝔼 u, armFlag (G x u ∧ G y u) := by
  rw [expect_comm]
  refine (meanSquareArm _).trans ?_
  calc
    _ ≤ 𝔼 u, 𝔼 x, 𝔼 y ∈ classOf o x, armFlag (G x u ∧ G y u) := by
      apply expect_le_expect
      intro u _
      let q (x : X) := armFlag (G x u)
      rw [← armMarginal o q]
      refine (meanSquareArm _).trans ?_
      rw [fiberSecondMoment]
      apply expect_le_expect
      intro x _
      apply expect_le_expect
      intro y _
      by_cases a : G x u <;> by_cases b : G y u <;> simp [q,armFlag,a,b]
    _ = _ := by
      rw [expect_comm]
      apply expect_congr rfl
      intro x _
      rw [expect_comm]

end Classes

variable {Y Z E : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- The chosen second map is determined *only* by the first observation. -/
def obs (f : X →+ Y) (g : f.range → X →+ Z) (x : X) : Y × Z :=
  (f x, g (f.rangeRestrict x) x)

/-- On a fixed retained class the adaptive observation is an additive map. -/
theorem obs_iff (f : X →+ Y) (g : f.range → X →+ Z) (x y : X) :
    obs f g y = obs f g x ↔
      (f.prod (g (f.rangeRestrict x))) y = (f.prod (g (f.rangeRestrict x))) x := by
  change (f y, g (f.rangeRestrict y) y) = (f x, g (f.rangeRestrict x) x) ↔
    (f y, g (f.rangeRestrict x) y) = (f x, g (f.rangeRestrict x) x)
  rw [Prod.mk.injEq, Prod.mk.injEq]
  by_cases eq : f y = f x
  · rw [show f.rangeRestrict y = f.rangeRestrict x from Subtype.ext eq]
  · simp only [eq, false_and]

variable [Fintype X] [Fintype Y] [Fintype Z] {p k r : ℕ}

theorem classSize (f : X →+ Y) (g : f.range → X →+ Z) (hp : 0 < p)
    (hr : r+2 = k) (hx : Nat.card X = p^(16*k))
    (hy : Nat.card (Y × Z) ≤ p^(16*r+12)) (x : X) :
    p^20 ≤ (classOf (obs f g) x).card := by
  have h := fiberSize hp hr hx hy (f.prod (g (f.rangeRestrict x))) x
  have e : {z // (f.prod (g (f.rangeRestrict x))) z = (f.prod (g (f.rangeRestrict x))) x} ≃
      ↥(classOf (obs f g) x) :=
    Equiv.subtypeEquivRight (fun z => (obs_iff f g x z).symm.trans mem_classOf.symm)
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe] at h
  exact h

variable [Field E] [Fintype E]

omit [Fintype X] [Fintype Y] [Fintype Z] [AddCommGroup X] [AddCommGroup Y]
  [AddCommGroup Z] [Fintype E] in
def conflict (G : X → (Fin 20 → E) → Prop) (enc : X → (Fin 20 → Bool) → E)
    (x y : X) (u : Fin 20 → E) : Prop :=
  G x u ∧ G y u ∧ Point.mle 20 (enc x) u ≠ Point.mle 20 (enc y) u

omit [Fintype X] [AddCommGroup X] in
theorem comparePair (G : X → (Fin 20 → E) → Prop) (enc : X → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (x y : X) :
    (𝔼 u, armFlag (G x u ∧ G y u)) ≤
    (𝔼 u, armFlag (conflict G enc x y u)) + armFlag (x = y) + 20/(Fintype.card E:ℚ) := by
  rw [add_assoc]
  have step : (𝔼 u, armFlag (Point.mle 20 (enc x) u = Point.mle 20 (enc y) u)) ≤
      armFlag (x = y) + 20/(Fintype.card E:ℚ) := by
    by_cases eq : x = y
    · subst y
      simp only [armFlag, ite_true, Fintype.expect_const]
      exact le_add_of_nonneg_right (div_nonneg (by decide) (Nat.cast_nonneg _))
    · simp only [armFlag, eq, ite_false, zero_add]
      exact Point.distinguish20 enc inj eq
  refine le_trans ?_ (add_le_add (le_refl _) step)
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro u _
  by_cases h : Point.mle 20 (enc x) u = Point.mle 20 (enc y) u <;>
    by_cases a : G x u <;> by_cases b : G y u <;> simp [armFlag,conflict,h,a,b]

/-- The collision terms are charged before selecting the accepting transcripts.
The inner draw is taken on the actual joint fiber. -/
theorem uniformArm (f : X →+ Y) (g : f.range → X →+ Z)
    (G : X → (Fin 20 → E) → Prop) (enc : X → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (hp : 0 < p) (hr : r+2 = k)
    (hx : Nat.card X = p^(16*k)) (hy : Nat.card (Y × Z) ≤ p^(16*r+12))
    (he : Fintype.card E = p^6) :
    (𝔼 x, 𝔼 u, armFlag (G x u))^2 ≤
    (𝔼 x, 𝔼 y ∈ classOf (obs f g) x, 𝔼 u, armFlag (conflict G enc x y u))
      + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  refine (classSquare (obs f g) G).trans ?_
  rw [← Fintype.expect_const (ι := X) (1/(p:ℚ)^20),
      ← Fintype.expect_const (ι := X) (20/(p:ℚ)^6),
      ← expect_add_distrib, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  let S := classOf (obs f g) x
  have diag : (𝔼 y ∈ S, armFlag (x = y)) ≤ 1/(p:ℚ)^20 := by
    have size : p^20 ≤ S.card := classSize f g hp hr hx hy x
    rw [expect_eq_sum_div_card]
    have h : (∑ y ∈ S, armFlag (x = y)) = 1 := by
      rw [sum_eq_single_of_mem x (show x ∈ S from mem_classOf.mpr rfl)]
      · simp [armFlag]
      · intro y _ hy'
        simp [armFlag,Ne.symm hy']
    rw [h]
    exact div_le_div_of_nonneg_left zero_le_one (pow_pos (Nat.cast_pos.mpr hp) _)
      (by exact_mod_cast size)
  calc
    _ ≤ 𝔼 y ∈ S, ((𝔼 u, armFlag (conflict G enc x y u)) +
        armFlag (x = y) + 20/(Fintype.card E:ℚ)) :=
      expect_le_expect fun y _ => comparePair G enc inj x y
    _ ≤ _ := by
      have ne : S.Nonempty := class_nonempty _ _
      rw [expect_add_distrib, expect_add_distrib, expect_const ne, he, Nat.cast_pow]
      exact add_le_add (add_le_add (le_refl _) diag) (le_refl _)

end
end R6.R3
