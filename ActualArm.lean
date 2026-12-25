import BindingAnchor

/-!
# The actual conditional sampling set

Once a first input has been registered, its retained columns and its own
target-root digest suffice to describe the second draw. The representative
used in the proof of the second moment never has to be found at run time.
-/

namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {F E : Type} [Field F] [Fintype F] {K k n p : ℕ}
  (α : Fin n → F) (J : Finset (Fin n)) (i : Block K) (z : Rest F K k i)
  (dig : OneBand F k → Fin K → Word) (eligible : OneBand F k → Prop)
  (anchor : Fin K → Word → (Fin 4 → OneBand F k) →+ (Fin 12 → F))

/-- One affine fiber. Its defining additive map uses the registered digest only. -/
def actualFiber (x : OneBand F k) : Finset (OneBand F k) :=
  classOf ((projection (k := k) α J).prod
    ((anchor i.2 (dig x i.2)).comp (insertRows F k i.1))) x

theorem actual_eq
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (x : OneBand F k) (hx : eligible x) :
    actualFiber α J i dig anchor x =
      classOf (obs (projection α J) (jointAnchor α J i dig eligible anchor)) x := by
  ext y
  rw [actualFiber,mem_classOf,mem_classOf,obs_iff]
  simp only [jointAnchor,commonDigest_at α J dig eligible constant x hx]

theorem actualCommitments
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (x y : OneBand F k) (hx : eligible x) (hy : eligible y)
    (same : y ∈ actualFiber α J i dig anchor x) :
    dig x = dig y ∧ ∀ r, anchor r (dig x r) (rootRows i z x r) =
      anchor r (dig y r) (rootRows i z y r) := by
  rw [actual_eq α J i dig eligible anchor constant x hx] at same
  exact bindingAnchor α J i z dig eligible anchor constant x y hx hy same

theorem actualArm [Field E] [Fintype E]
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (G : OneBand F k → (Fin 20 → E) → Prop) (sub : ∀ x u, G x u → eligible x)
    (enc : OneBand F k → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (hf : Fintype.card F = p)
    (gap : J.card + 2 = k) (he : Fintype.card E = p^6) :
    (𝔼 x, 𝔼 u, armFlag (G x u))^2 ≤
    (𝔼 x, 𝔼 y ∈ actualFiber α J i dig anchor x, 𝔼 u, armFlag (conflict G enc x y u))
      + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  refine (bandArm α J (jointAnchor α J i dig eligible anchor) G enc inj hf gap he).trans ?_
  refine add_le_add (add_le_add ?_ (le_refl _)) (le_refl _)
  apply expect_le_expect
  intro x _
  by_cases hx : eligible x
  · rw [actual_eq α J i dig eligible anchor constant x hx]
  · have bad : ∀ u, ¬ G x u := fun u gu => hx (sub x u gu)
    simp [conflict,bad,armFlag]

end
end R6.R3
