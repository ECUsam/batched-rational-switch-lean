import Clean

/-!
# A structural input to the ambiguity budget

Each comparison identifies one coordinate of the original uniform experiment
and a target determined after hiding that coordinate. Coordinates may differ
between comparisons. Neither the prior history nor successful construction is
used as a conditioning event.
-/

namespace R6
open Finset
open scoped BigOperators

/-- A local witness in a finite product, without a probability field. -/
structure FreshCoordinate (Ω : Type) (m : ℕ) (E : Ω → Prop) : Type 1 where
  H : Type
  [finite : Fintype H]
  [inhabited : Nonempty H]
  split : Ω ≃ H × Fin m
  target : H → Fin m
  hit : ∀ w, E w → (split w).2 = target (split w).1

attribute [instance] FreshCoordinate.finite FreshCoordinate.inhabited

/-- Structural certificates of the first offending comparison. In particular,
no independence is required across the family of possible witnesses. -/
structure FreshBudget {Ω : Type} [Fintype Ω] (clean : Ω → Prop) (K n p : ℕ) : Type 1 where
  output : SetupPair K n → Ω → Prop
  repeated : FirstPair K n → Ω → Prop
  witness : ∀ w, ¬clean w → (∃ i, output i w) ∨ (∃ i, repeated i w)
  output_coord : ∀ i, FreshCoordinate Ω (2^256) (output i)
  repeated_coord : ∀ i, FreshCoordinate Ω (p^16) (repeated i)

variable {Ω : Type} [Fintype Ω] {clean : Ω → Prop} {K n p : ℕ}

theorem FreshCoordinate.bound {m : ℕ} {E : Ω → Prop} (d : FreshCoordinate Ω m E) :
    (𝔼 w, armFlag (E w)) ≤ 1 / (m : ℚ) :=
  freshTarget E d.split d.target d.hit

/-- Discharge the two local per-comparison bounds from finite bijections. -/
def FreshBudget.toBudget (d : FreshBudget clean K n p) : CleanBudget clean K n p where
  output := d.output
  repeated := d.repeated
  witness := d.witness
  output_prob i := (d.output_coord i).bound
  repeated_prob i := (d.repeated_coord i).bound

end R6