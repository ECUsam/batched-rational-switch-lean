import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Local interpolation on the labelled roots

One fresh band contains eight quadratic field rows, written in sixteen
base-field coordinates. Evaluation points belong to the base field.
For every root independently, any at most k prescribed columns can be
interpolated, including the case of no selected columns.
-/

namespace R6
open Finset Polynomial

variable {K n k : ℕ} {F : Type*} [Field F]

/-- One column of one band of the independently encoded roots. -/
def rsBand (α : Fin n → F) (x : Fin K → Fin 16 → Fin k → F)
    (u : Fin K × Fin n) : Fin 16 → F :=
  fun b => ∑ m : Fin k, x u.1 b m * α u.2 ^ m.val

theorem rsBand_add (α : Fin n → F) (x y : Fin K → Fin 16 → Fin k → F)
    (u : Fin K × Fin n) :
    rsBand α (x + y) u = rsBand α x u + rsBand α y u := by
  funext b
  simp only [rsBand, Pi.add_apply, add_mul, sum_add_distrib]

private theorem interpRow (α : Fin n → F) (inj : Function.Injective α)
    (J : Finset (Fin n)) (h : J.card ≤ k) (f : Fin n → F) :
    ∃ w : Fin k → F, ∀ j ∈ J, (∑ m : Fin k, w m * α j ^ m.val) = f j := by
  let p := Lagrange.interpolate J α f
  refine ⟨fun m => p.coeff m.val, fun j hj => ?_⟩
  have hinj : Set.InjOn α J := inj.injOn
  have deg : p.natDegree < k := by
    by_cases hz : p = 0
    · rw [hz, natDegree_zero]
      exact lt_of_lt_of_le (card_pos.mpr ⟨j,hj⟩) h
    · apply (natDegree_lt_iff_degree_lt hz).mpr
      exact lt_of_lt_of_le (Lagrange.degree_interpolate_lt f hinj) (Nat.cast_le.mpr h)
  rw [Fin.sum_univ_eq_sum_range (fun m => p.coeff m * α j ^ m) k,
    ← eval_eq_sum_range' deg]
  exact Lagrange.eval_interpolate_at_node f hinj hj

/-- Restricted evaluation is onto all blocks, with a separate cap per
root. Different roots may prescribe different data at a common label. -/
theorem rsBand_onto (α : Fin n → F) (inj : Function.Injective α)
    (D : Finset (Fin K × Fin n))
    (cap : ∀ i, ((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ D)).card ≤ k) :
    ∀ y : ↥D → Fin 16 → F, ∃ z : Fin K → Fin 16 → Fin k → F,
      ∀ c : ↥D, rsBand α z c = y c := by
  intro y
  let J (i : Fin K) := (univ : Finset (Fin n)).filter (fun j => (i,j) ∈ D)
  let f := Function.extend (Subtype.val : ↥D → Fin K × Fin n) y 0
  have row (i : Fin K) (b : Fin 16) :=
    interpRow α inj (J i) (cap i) (fun j => f (i,j) b)
  let z (i : Fin K) (b : Fin 16) := (row i b).choose
  refine ⟨z, ?_⟩
  rintro ⟨⟨i,j⟩,hc⟩
  funext b
  have hj : j ∈ J i := mem_filter.mpr ⟨mem_univ _,hc⟩
  have hf : f (i,j) = y ⟨(i,j),hc⟩ :=
    Subtype.val_injective.extend_apply y 0 ⟨(i,j),hc⟩
  exact ((row i b).choose_spec j hj).trans (congrFun hf b)

end R6