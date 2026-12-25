import Native
import Record
import Admission
import CoupledBinding

/-! Theorem 1 in the finite replay model, with all counting steps composed.
The games are structural interfaces. A concrete protocol must supply them.
No marginal probability, conditional square, coverage, or short-proof bound
is an input to either theorem below. -/
namespace R6
open Finset
open scoped BigOperators Classical
noncomputable section
variable {K n k V L p : ℕ} {T F : Type} [Field F]

abbrev Word := Fin (2^256)
abbrev Input (K p L : ℕ) := Public K p × Script L
abbrev NativeSample (T F : Type) (K k : ℕ) := Sample T (Rows K k F)

/-- The generation order is fixed before messages are drawn. Sorting is
part of the replay. Slots are either inactive or a 256-bit state with one
candidate band block; noncanonical blocks may be marked inactive. -/
structure Batch (T F : Type) [Field F] (p K n k V L : ℕ) where
  small : p ≤ 2^31
  points : Fin n → F
  injective : Function.Injective points
  oracle : T → Table Word (Fin 16 → F) n
  data : NativeSample T F K k → Input K p L
  reads : T → Input K p L → Fin V → Option (Word × (Fin 16 → F))
  accepts : T → Input K p L → Prop
  regular : NativeSample T F K k → Prop

namespace Batch
variable (d : Batch T F p K n k V L)

def query (t : T) : Header K L → Fin V → Option (Word × (Fin 16 → F)) :=
  Function.extend (recordCode K L d.small) (d.reads t) (fun _ _ => none)

theorem query_eq (t : T) (u : Input K p L) :
    d.query t (recordCode K L d.small u) = d.reads t u :=
  (recordCode K L d.small).injective.extend_apply _ _ _

def run : Standard T Word d.points d.injective K k V L where
  table := d.oracle
  record a := recordCode K L d.small (d.data a)
  replay t h u := (d.query t h u).getD (0,0)
  used t h := univ.filter fun u => (d.query t h u).isSome
  accept a := d.accepts a.1 (d.data a)
  regular := d.regular

/-- Short-record encoding and disabled slots do not change which keys were read. -/
theorem access_iff (a : NativeSample T F K k) (i : Block K) (j : Fin n) :
    j ∈ d.run.access i a ↔ ∃ u, d.reads a.1 (d.data a) u =
      some (incoming (code K k d.points d.injective) (d.oracle a.1) a.2 i.1 (i.2,j),
          payload (code K k d.points d.injective) a.2 i.1 (i.2,j)) := by
  simp only [Run.access, run, mem_filter, mem_univ, true_and, query_eq]
  apply exists_congr
  intro u
  cases d.reads a.1 (d.data a) u <;> simp

variable [Fintype T] [Fintype F] [Nonempty T]

/-- Budgeted honest acceptance is the ordinary completeness assumption.
Ambiguity is discharged separately by exposing fresh coordinates. -/
structure Conditions (d : Batch T F p K n k V L) (δ : ℚ) where
  card : Fintype.card F = p
  complete : 1-δ ≤ 𝔼 a, if d.run.accept a then (1:ℚ) else 0
  prefixReads : FreshBudget d.run.separated K n p

variable {d} {δ ε e : ℚ} {r s threshold : ℕ}

def Conditions.admitRun (h : Conditions d δ) : Honest d.run p δ where
  size := h.card
  complete := h.complete
  clean := h.prefixReads.toBudget

omit [Nonempty T] in
theorem contained_mass (d : Batch T F p K n k V L)
    (i : Block K) (J : Finset (Fin n)) :
    hitMass d.run.good d.run.access i J =
      𝔼 a, if d.run.contained i J a then (1:ℚ) else 0 := by
  unfold hitMass
  apply expect_congr rfl
  intro a _
  by_cases ha : d.run.contained i J a
  · rw [ite_eq_left ha, ite_eq_left (show d.run.good a ∧ d.run.access i a ⊆ J from ha)]
  · rw [ite_eq_right ha, ite_eq_right (show ¬(d.run.good a ∧ d.run.access i a ⊆ J) from ha)]

/-- Single registration. A retained-label game is supplied for each fixed
index and subset. Its marginal follows from swapping fresh table coordinates. -/
theorem firstSnapshot [NeZero K] (h : Conditions d δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k) (ht : r < threshold)
    (games : ∀ i (J : Finset (Fin n)), J.card = r →
      CoupledSnapshot (d.run.contained i J) ε r threshold) :
    (1-δ-delta K n p) - ε / rho n r s ≤ cost K L V p (4*K*s) := by
  refine main_count _ h.admitRun hr hs hk ?_
  intro i J hj
  rw [contained_mass]
  exact (games i J hj).bound ht

/-- Two stateless verifications of a common commitment list and point.
The retained dimension has two columns of slack. We charge the joint game
once and use a rational upper bound e for its square root. -/
theorem twoBindings [NeZero K] (h : Conditions d δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (gap : r+2 = k)
    (he : 0 ≤ e) (sq : ε + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 ≤ e^2)
    (games : ∀ i (J : Finset (Fin n)), J.card = r →
      CoupledBinding (d.run.contained i J) ε p) :
    (1-δ-delta K n p) - e / rho n r s ≤ cost K L V p (4*K*s) := by
  refine main_count _ h.admitRun hr hs (by omega) ?_
  intro i J hj
  rw [contained_mass]
  exact root_bound (games i J hj).bound he sq

end Batch
end
end R6
