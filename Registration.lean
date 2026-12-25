import Frozen

/-! The number of *different* roots frozen by a joint R3 transcript
is at most the number of paid permutation edges plus the total multiplicity
of external registrations. The prefix may interleave the two sources. -/
namespace R6.R3
open Finset
open scoped Classical
noncomputable section
variable {K E R : Type} [Fintype R]

def directory (s : Ledger K E R) : Finset R :=
  univ.filter fun r => s.snap r ≠ none

theorem registered (s : Ledger K E R) (r : R) :
    directory (register s r) = insert r (directory s) := by
  ext q
  simp only [directory, mem_filter, mem_univ, true_and,mem_insert]
  by_cases eq : q = r
  · subst q
    cases h : s.snap r <;> simp [register,h]
  · simp [register,eq]

theorem one_slot (s : Ledger K E R) (o : Option R) :
    (directory (recognize s o)).card ≤ (directory s).card + 1 := by
  cases o with
  | none => simp [recognize]
  | some r =>
    rw [recognize,registered]
    exact card_insert_le _ _

theorem edge_irrelevant (s : Ledger K E R) (e : E) :
    directory (afterEdge s e) = directory s := rfl

variable (p : Policy K E R)

theorem directory_step (s : Ledger K E R) (a : Action K E R)
    (paid : (directory s).card ≤ s.edges.card + s.external) :
    (directory (step p s a)).card ≤
      (step p s a).edges.card + (step p s a).external := by
  rw [edges_step, external_step]
  cases a with
  | compress k =>
    have eq : directory (step p s (.compress k)) = directory s := rfl
    rw [eq]
    simpa [edgeSet,submits] using paid
  | abandon => simpa [step,edgeSet,submits] using paid
  | inverse y =>
    have sub : s.edges.card ≤ (s.edges ∪ edgeSet p (.inverse y)).card :=
      card_le_card subset_union_left
    have eq : directory (step p s (.inverse y)) = directory s := by
      rw [step]
      split <;> rfl
    rw [eq]
    exact paid.trans (Nat.add_le_add sub (Nat.le_add_right _ _))
  | submit r =>
    rw [step,registered]
    simp only [edgeSet,union_empty,submits]
    have h : directory {s with external := s.external + 1} = directory s := rfl
    rw [h]
    exact (card_insert_le _ _).trans (by omega)
  | forward e =>
    by_cases he : e ∈ s.edges
    · simpa [step,he,edgeSet,submits] using paid
    · rw [step,ite_eq_right he,edge_irrelevant]
      simp only [edgeSet,submits,union_singleton, card_insert_of_notMem he]
      exact (one_slot _ _).trans (by omega)

theorem directory_bound (es : List (Action K E R)) :
    (directory (log p es)).card ≤ P p es + U p es := by
  unfold P U
  induction es using List.reverseRecOn with
  | nil => simp [directory,log,initial]
  | append_singleton es a ih =>
    rw [log_snoc]
    exact directory_step p _ a ih

end
end R6.R3
