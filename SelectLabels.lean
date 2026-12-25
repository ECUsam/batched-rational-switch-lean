import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Data.Fintype.BigOperators

/-!
# Selecting a witness from the capped coverage

Each root and band contributes at most its cap, even when many more labels
were observed. Selection does not impose any independence across roots.
-/

namespace R6
open Finset

private theorem leftSlices {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq α] [DecidableEq β] (A : Finset (α × β)) :
    (∑ a : α, ((univ : Finset β).filter (fun b => (a,b) ∈ A)).card) = A.card := by
  calc
    _ = ((univ : Finset (α × β)).filter (· ∈ A)).card := by
      simp only [Finset.card_filter, Fintype.sum_prod_type]
    _ = A.card := by simp

/-- A partition by the four band indices, without counting any label twice. -/
theorem sliceSum {K n : ℕ} (A : Finset (Fin 4 × (Fin K × Fin n))) :
    (∑ b : Fin 4, ((Finset.univ : Finset (Fin K × Fin n)).filter
      (fun c => (b,c) ∈ A)).card) = A.card :=
  leftSlices A

/-- Select exactly S labels, after capping the number in each root and band. -/
theorem selectLabels {K n k S : ℕ} (D : Fin 4 × Fin K → Finset (Fin n))
    (h : S ≤ ∑ i, min (D i).card k) :
    ∃ A : Finset (Fin 4 × (Fin K × Fin n)), A.card = S ∧
      (∀ a ∈ A, a.2.2 ∈ D (a.1,a.2.1)) ∧
      (∀ b i, ((Finset.univ : Finset (Fin n)).filter
        (fun j => (b,i,j) ∈ A)).card ≤ k) := by
  have pick (i : Fin 4 × Fin K) : ∃ T ⊆ D i, T.card = min (D i).card k :=
    exists_subset_card_eq (min_le_left _ _)
  choose T tsub tcard using pick
  let U := (univ : Finset (Fin 4 × (Fin K × Fin n))).filter
    (fun a => a.2.2 ∈ T (a.1, a.2.1))
  have ucard : U.card = ∑ i, min (D i).card k := by
    rw [← sliceSum U, Fintype.sum_prod_type]
    refine sum_congr rfl ?_
    intro b _
    rw [← leftSlices]
    refine sum_congr rfl ?_
    intro i _
    simp [U, tcard]
  obtain ⟨A, sub, sz⟩ := exists_subset_card_eq (h.trans ucard.ge)
  refine ⟨A, sz, fun a ha => tsub _ (mem_filter.mp (sub ha)).2, ?_⟩
  intro b i
  have hs : ((univ : Finset (Fin n)).filter (fun j => (b,i,j) ∈ A)) ⊆ T (b,i) := by
    intro j hj
    exact (mem_filter.mp (sub (mem_filter.mp hj).2)).2
  exact (card_le_card hs).trans ((tcard _).le.trans (min_le_right _ _))

end R6