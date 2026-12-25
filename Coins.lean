import ActualArm
import Reorder

/-!
# Fresh private verifier coins for both checks

The point and the registration data are shared. Conditioned on them and
the two messages, the two verifier coin vectors have the product law.
The two private tapes do not contribute to the number of anchor constraints.
-/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

set_option synthInstance.maxSize 512

variable {C R E F : Type} {K k n p : ℕ} [Fintype C]

section Order
variable [Fintype R] [Fintype E] [Fintype F]

theorem reorderCoins (i : Block K)
    (f : R → C → Hash → (Fin n → Word) → Msg F K k → Pt E → ℚ) :
    (𝔼 w : World (R × C) E F K k, 𝔼 h,
      f w.1.1.1.1 w.1.1.1.2 w.1.2 h w.2 w.1.1.2) =
    (𝔼 v : (R × Hash × (Fin n → Word)) × Rest F K k i, 𝔼 x, 𝔼 u, 𝔼 c,
      f v.1.1 c v.1.2.1 v.1.2.2 ((splitBand F k i).symm (v.2,x)) u) := by
  rw [reorderBand i (fun r : R × C => f r.1 r.2)]
  let e : (((R × C) × Hash × (Fin n → Word)) × Rest F K k i) ≃
      (((R × Hash × (Fin n → Word)) × Rest F K k i) × C) :=
    { toFun := fun v => (((v.1.1.1,v.1.2),v.2),v.1.1.2)
      invFun := fun t => (((t.1.1.1,t.2),t.1.1.2),t.1.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let g := fun (v : (R × Hash × (Fin n → Word)) × Rest F K k i) x u c =>
    f v.1.1 c v.1.2.1 v.1.2.2 ((splitBand F k i).symm (v.2,x)) u
  have h := Fintype.expect_equiv e
    (fun v => 𝔼 x, 𝔼 u, g (e v).1 x u (e v).2)
    (fun t => 𝔼 x, 𝔼 u, g t.1 x u t.2) (fun _ => rfl)
  rw [← univ_product_univ (α := (R × Hash × (Fin n → Word)) × Rest F K k i)
    (β := C), expect_product] at h
  refine h.trans ?_
  apply expect_congr rfl
  intro v _
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]

end Order

variable [Nonempty C]
section Square
variable {X W U : Type} [Fintype X] [Nonempty X] [Fintype U] [Nonempty U]

omit [Nonempty C] in
theorem coinsSquare (o : X → W) (G : X → U → C → Prop) :
    (𝔼 x, 𝔼 u, 𝔼 c, armFlag (G x u c))^2 ≤
      𝔼 x, 𝔼 y ∈ classOf o x, 𝔼 u, 𝔼 c, 𝔼 d, armFlag (G x u c ∧ G y u d) := by
  rw [expect_comm]
  refine (meanSquareArm _).trans ?_
  calc
    _ ≤ 𝔼 u, 𝔼 x, 𝔼 y ∈ classOf o x, 𝔼 c, 𝔼 d, armFlag (G x u c ∧ G y u d) := by
      apply expect_le_expect
      intro u _
      let q (x : X) := 𝔼 c, armFlag (G x u c)
      rw [← armMarginal o q]
      refine (meanSquareArm _).trans ?_
      rw [fiberSecondMoment]
      apply expect_le_expect
      intro x _
      apply expect_le_expect
      intro y _
      unfold q
      rw [expect_mul_expect]
      apply expect_le_expect
      intro c _
      apply expect_le_expect
      intro d _
      by_cases a : G x u c <;> by_cases b : G y u d <;> simp [armFlag,a,b]
    _ = _ := by
      rw [expect_comm]
      apply expect_congr rfl
      intro x _
      rw [expect_comm]

end Square

section Pairs
variable {X : Type} [Field E] [Fintype E]

theorem coinsPair (G : X → Pt E → C → Prop) (enc : X → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (x y : X) :
    (𝔼 u, 𝔼 c, 𝔼 d, armFlag (G x u c ∧ G y u d)) ≤
    (𝔼 u, 𝔼 c, 𝔼 d, armFlag (G x u c ∧ G y u d ∧
      Point.mle 20 (enc x) u ≠ Point.mle 20 (enc y) u))
        + armFlag (x = y) + 20/(Fintype.card E:ℚ) := by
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
  let e := armFlag (Point.mle 20 (enc x) u = Point.mle 20 (enc y) u)
  have copy : (𝔼 _ : C, 𝔼 _ : C, e) = e := by simp
  change _ ≤ _ + e
  rw [← copy, ← expect_add_distrib]
  apply expect_le_expect
  intro c _
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro d _
  by_cases h : Point.mle 20 (enc x) u = Point.mle 20 (enc y) u <;>
    by_cases a : G x u c <;> by_cases b : G y u d <;> simp [e,armFlag,h,a,b]

end Pairs

variable [Field F] [Fintype F] [Field E] [Fintype E]
  (α : Fin n → F) (J : Finset (Fin n)) (i : Block K)
  (dig : OneBand F k → Fin K → Word) (eligible : OneBand F k → Prop)
  (anchor : Fin K → Word → (Fin 4 → OneBand F k) →+ (Fin 12 → F))

theorem coinsArm
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (G : OneBand F k → Pt E → C → Prop) (sub : ∀ x u c, G x u c → eligible x)
    (enc : OneBand F k → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (hf : Fintype.card F = p)
    (gap : J.card + 2 = k) (he : Fintype.card E = p^6) :
    (𝔼 x, 𝔼 u, 𝔼 c, armFlag (G x u c))^2 ≤
    (𝔼 x, 𝔼 y ∈ actualFiber α J i dig anchor x, 𝔼 u, 𝔼 c, 𝔼 d,
      armFlag (G x u c ∧ G y u d ∧ Point.mle 20 (enc x) u ≠ Point.mle 20 (enc y) u))
      + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  let g := jointAnchor α J i dig eligible anchor
  let o := obs (projection α J) g
  refine (coinsSquare o G).trans ?_
  rw [← Fintype.expect_const (ι := OneBand F k) (1/(p:ℚ)^20),
      ← Fintype.expect_const (ι := OneBand F k) (20/(p:ℚ)^6),
      ← expect_add_distrib, ← expect_add_distrib]
  apply expect_le_expect
  intro x _
  let S := classOf o x
  have hp : 0 < p := hf ▸ Fintype.card_pos
  have diag : (𝔼 y ∈ S, armFlag (x = y)) ≤ 1/(p:ℚ)^20 := by
    have size : p^20 ≤ S.card := by
      refine classSize _ g hp gap ?_ ?_ x
      · simp only [Nat.card_eq_fintype_card, OneBand, Fintype.card_fun, Fintype.card_fin, hf]
        rw [← pow_mul, Nat.mul_comm]
      · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
          Fintype.card_coe, hf, ← pow_mul, pow_add, le_refl]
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
    _ ≤ 𝔼 y ∈ S, ((𝔼 u, 𝔼 c, 𝔼 d,
        armFlag (G x u c ∧ G y u d ∧ Point.mle 20 (enc x) u ≠ Point.mle 20 (enc y) u)) +
        armFlag (x = y) + 20/(Fintype.card E:ℚ)) :=
      expect_le_expect fun y _ => coinsPair G enc inj x y
    _ ≤ _ := by
      have ne : S.Nonempty := class_nonempty _ _
      rw [expect_add_distrib, expect_add_distrib, expect_const ne, he, Nat.cast_pow]
      refine add_le_add (add_le_add ?_ diag) (le_refl _)
      by_cases hx : eligible x
      · rw [actual_eq α J i dig eligible anchor constant x hx]
      · have bad : ∀ u c, ¬ G x u c := fun u c gu => hx (sub x u c gu)
        simp [bad,armFlag]


end
end R6.R3
