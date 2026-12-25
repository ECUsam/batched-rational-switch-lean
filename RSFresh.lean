import Admission
import RS

/-!
# First-band comparisons for the native encoding

For a fixed label, a difference of the two root blocks is a uniformly
distributed vector of sixteen field elements. A section is obtained by
changing only the constant coefficients of one root. The rest of the
experiment, including all public tables, remains in the other factor.
-/

namespace R6
open Finset
open scoped Classical
noncomputable section

variable {Ω U X B : Type}

/-- Split a surjective additive observation from a uniform source by its section. -/
def additiveSplit [AddCommGroup X] [AddCommGroup B] (f : X → B)
    (add : ∀ x y, f (x+y) = f x + f y)
    (s : B → X) (section_eq : ∀ y, f (s y) = y) :
    X ≃ {x : X // f x = 0} × B where
  toFun x := (⟨x - s (f x), by
    have h : f (x - s (f x)) + f (s (f x)) = f x := by rw [← add, sub_add_cancel]
    exact add_right_cancel (show f (x - s (f x)) + f (s (f x)) =
      0 + f (s (f x)) from h.trans (by rw [zero_add, section_eq]))⟩, f x)
  invFun p := p.1.val + s p.2
  left_inv x := sub_add_cancel _ _
  right_inv p := by
    rcases p with ⟨⟨x,hx⟩,y⟩
    apply Prod.ext
    · apply Subtype.ext
      change x + s y - s (f (x + s y)) = x
      rw [add, hx, zero_add, section_eq, add_sub_cancel_right]
    · change f (x + s y) = y
      rw [add, hx, zero_add, section_eq]

/-- Pull a zero-target comparison back along a visible product decomposition. -/
def FreshCoordinate.ofAdditive [Fintype U] [Nonempty U] [Fintype X] [Fintype B]
    [AddCommGroup X] [AddCommGroup B] {m : ℕ} {E : Ω → Prop}
    (e : Ω ≃ U × X) (f : X → B)
    (add : ∀ x y, f (x + y) = f x + f y)
    (s : B → X) (section_eq : ∀ y, f (s y) = y)
    (card : Fintype.card B = m)
    (hit : ∀ w, E w → f (e w).2 = 0) :
    FreshCoordinate Ω m E := by
  let Y := {x : X // f x = 0}
  letI : Nonempty Y := ⟨⟨s 0,section_eq 0⟩⟩
  let eb := Fintype.equivFinOfCardEq card
  let g := additiveSplit f add s section_eq
  let decomp : Ω ≃ (U × Y) × Fin m :=
    e.trans (((Equiv.refl U).prodCongr g).trans ((Equiv.prodAssoc U Y B).symm.trans
      ((Equiv.refl (U × Y)).prodCongr eb)))
  exact { H := U × Y
          split := decomp
          target := fun _ => eb 0
          hit := fun w hw => congrArg eb (hit w hw) }

abbrev RawBand (F : Type) (K k : ℕ) := Fin K → Fin 16 → Fin k → F

variable {F : Type} [Field F] {K n k p : ℕ}

/-- Same-label comparison at two distinct roots. No injectivity assumption on
evaluation points is needed for the single-coordinate marginal. -/
def firstPairCoordinate [Fintype U] [Nonempty U] [Fintype F] {E : Ω → Prop}
    (pack : Ω ≃ U × RawBand F K k) (card : Fintype.card F = p) (hk : 0 < k)
    (α : Fin n → F) (i i' : Fin K) (ne : i ≠ i') (j : Fin n)
    (hit : ∀ w, E w →
      rsBand α (pack w).2 (i,j) = rsBand α (pack w).2 (i',j)) :
    FreshCoordinate Ω (p^16) E := by
  let f (x : RawBand F K k) := rsBand α x (i,j) - rsBand α x (i',j)
  let s (b : Fin 16 → F) : RawBand F K k :=
    fun a r m => if a = i ∧ m = ⟨0,hk⟩ then b r else 0
  refine FreshCoordinate.ofAdditive pack f ?_ s ?_ ?_ ?_
  · intro x y
    unfold f
    rw [rsBand_add, rsBand_add, add_sub_add_comm]
  · intro b
    funext r
    have hv : rsBand α (s b) (i,j) r = b r := by
      unfold rsBand
      rw [sum_eq_single_of_mem (⟨0,hk⟩ : Fin k) (mem_univ _)]
      · simp [s]
      · intro m _ hne
        simp [s,hne]
    have hz : rsBand α (s b) (i',j) r = 0 := by simp [rsBand,s,Ne.symm ne]
    change rsBand α (s b) (i,j) r - rsBand α (s b) (i',j) r = b r
    rw [hv,hz,sub_zero]
  · rw [Fintype.card_fun, Fintype.card_fin, card]
  · exact fun w hw => sub_eq_zero.mpr (hit w hw)

/-- Both roots of one unordered pair agree in the specified column. -/
def firstRepeat (pack : Ω ≃ U × RawBand F K k) (α : Fin n → F)
    (i : FirstPair K n) (w : Ω) : Prop :=
  ∀ a ∈ i.2.val, ∀ b ∈ i.2.val,
    rsBand α (pack w).2 (a,i.1) = rsBand α (pack w).2 (b,i.1)

/-- Native construction. Only output comparisons need a split certificate
from the oracle model; all first-band comparisons use the same product
decomposition of the honest message source. -/
def FreshBudget.ofRS [Fintype Ω] [Fintype U] [Nonempty U] [Fintype F]
    {clean : Ω → Prop}
    (pack : Ω ≃ U × RawBand F K k) (card : Fintype.card F = p)
    (hk : 0 < k) (α : Fin n → F)
    (output : SetupPair K n → Ω → Prop)
    (output_coord : ∀ i, FreshCoordinate Ω (2^256) (output i))
    (witness : ∀ w, ¬clean w → (∃ i, output i w) ∨
      (∃ i, firstRepeat pack α i w)) :
    FreshBudget clean K n p where
  output := output
  repeated := firstRepeat pack α
  witness := witness
  output_coord := output_coord
  repeated_coord i := by
    have pair : ∃ a b : Fin K, a ≠ b ∧ i.2.val = {a,b} :=
      card_eq_two.mp ((mem_powersetCard.mp i.2.property).2)
    let a := pair.choose
    let b := pair.choose_spec.choose
    have h : a ≠ b ∧ i.2.val = {a,b} := pair.choose_spec.choose_spec
    refine firstPairCoordinate pack card hk α a b h.1 i.1 ?_
    intro w hw
    exact hw a (by rw [h.2]; simp) b (by rw [h.2]; simp)

end
end R6