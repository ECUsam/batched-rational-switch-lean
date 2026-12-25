import FiberSize
import Point

/-!
# A binding test with explicit fiber and multilinear point sampling

The commitment, common coefficients and all shared randomness except for
the independent point are in H. The point type does not depend on H or W.
The only probability inputs are the one-view marginal and the binding game.
-/

namespace R6

open Finset ReaderTree
open scoped BigOperators Classical

noncomputable section

/-- Private responses are used only for the designated keys. -/
def localResponses {K V : Type} (realTable privateTable : K → V) (designated : K → Prop)
    (k : K) : V := if designated k then privateTable k else realTable k

structure ConcreteBinding (mass eps : ℚ) (p : ℕ) where
  H : Type
  W : Type
  Z : Type
  E : Type
  Key : Type
  Answer : Type
  [shared : Fintype H]
  [tapes : Fintype W]
  [sharedNE : Nonempty H]
  [tapesNE : Nonempty W]
  [field : Field E]
  [finite : Fintype E]
  extension : Fintype.card E = p^6
  sample : H → W → Z
  fibers : ∀ h, FiberSampling p (sample h)
  encode : Z → (Fin 20 → Bool) → E
  injective : Function.Injective encode
  actual : H → Key → Answer
  replies : H → W → Key → Answer
  designated : H → W → Key → Prop
  clean : H → W → Prop
  program : H → (Fin 20 → E) → W → ReaderTree Key Answer
  marginal : mass = 𝔼 h, 𝔼 u, 𝔼 w, armFlag (clean h w ∧
    accepts (localResponses (actual h) (replies h w) (designated h w)) (program h u w) ∧
    avoids (localResponses (actual h) (replies h w) (designated h w)) (designated h w)
      (program h u w))
  security : (𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v, armFlag (accepts (actual h) (program h u w) ∧
    accepts (actual h) (program h u v) ∧
    Point.mle 20 (encode (sample h w)) u ≠ Point.mle 20 (encode (sample h v)) u)) ≤ eps

attribute [instance] ConcreteBinding.shared ConcreteBinding.tapes
  ConcreteBinding.sharedNE ConcreteBinding.tapesNE ConcreteBinding.field ConcreteBinding.finite

namespace ConcreteBinding

variable {mass eps : ℚ} {p : ℕ}

/-- Discharge both collision terms. The two arms use the same actual table. -/
def toTest (d : ConcreteBinding mass eps p) :
    BindingTest mass eps (1 / (p : ℚ)^20) (20 / (p : ℚ)^6) where
  H := d.H
  U := Fin 20 → d.E
  W := d.W
  Z := d.Z
  Y := d.E
  Key := d.Key
  Answer := d.Answer
  sample := d.sample
  eval z := Point.mle 20 (d.encode z)
  actual := d.actual
  ideal h w := localResponses (d.actual h) (d.replies h w) (d.designated h w)
  missing := d.designated
  sameReads := by
    intro h w k hk
    simp [localResponses, hk]
  clean := d.clean
  program := d.program
  marginal := d.marginal
  security := d.security
  fiber h w := (d.fibers h).bound w
  distinguish := by
    intro h w v ne
    have t := Point.distinguish20 d.encode d.injective ne
    rw [d.extension, Nat.cast_pow] at t
    exact t
  point_nonneg := div_nonneg (by exact_mod_cast (Nat.zero_le 20))
    (pow_nonneg (Nat.cast_nonneg _) _)

theorem bound (d : ConcreteBinding mass eps p) :
    mass^2 ≤ eps + 1 / (p : ℚ)^20 + 20 / (p : ℚ)^6 := d.toTest.bound

end ConcreteBinding

end

end R6