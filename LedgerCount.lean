import NativeTrace
import Frozen
import Mathlib.Algebra.BigOperators.Intervals

/-! Exact length of the paid R3 forest prefix and the concrete frozen read set. -/
namespace R6.R3
open Finset FrozenLog
open scoped Classical
noncomputable section

namespace Merkle

private theorem sum_range_list (m : ℕ) (f : ℕ → ℕ) :
    ((List.range m).map f).sum = ∑ i ∈ range m, f i := by
  induction m with
  | zero => simp
  | succ m ih => simp [List.range_succ, ih, Finset.sum_range_succ]

variable {F : Type} [Field F] {n K k : ℕ} [NeZero n]
    (d : Shape F n) (x : Msg F K k) (a : Hash) (cfg : Params) (r : Fin K)

theorem interior_size (height : ℕ) :
    (interior d x a cfg r height).length = 2^height - 1 := by
  simp only [interior, List.length_flatMap, List.length_map, List.length_range]
  rw [sum_range_list]
  have f : (fun i => 2 ^ (height - (i+1))) = (fun i => (2:ℕ) ^ (height - 1 - i)) := by
    funext i
    rw [show height - (i+1) = height - 1 - i by omega]
  rw [f,Finset.sum_range_reflect (fun i => (2:ℕ)^i),Nat.geomSum_eq le_rfl]
  simp

theorem keys_size (height : ℕ) (h : n = 2^height) :
    (keys d x a cfg r height).length = 5*n+1 := by
  have pos := NeZero.pos n
  have len : ((List.finRange n).flatMap (leaf d x a r)).length = n*4 := by
    simp [List.length_flatMap, leaf]
  rw [keys,List.length_append,List.length_append,len,interior_size,← h]
  simp only [List.length_cons,List.length_nil]
  omega

def forest (height : ℕ) : List Key :=
  (List.finRange K).flatMap (fun i => keys d x a cfg i height)

theorem forest_size (height : ℕ) (h : n = 2^height) :
    (forest d x a cfg height).length = K*(5*n+1) := by
  simp [forest,List.length_flatMap, fun i => keys_size d x a cfg i height h]

theorem forest_contains (height : ℕ) :
    ∀ q ∈ keys d x a cfg r height, q ∈ forest d x a cfg height := by
  intro q hq
  exact List.mem_flatMap.mpr ⟨r,by simp,hq⟩

end Merkle

variable {K E R : Type} (p : Policy K E R)

/-- No additional raw accesses are needed to decide the column-count
event. The frozen sequence itself is sufficient. -/
def snapRead {V : Type} {n : ℕ} (es : List (Action K E R)) (reg : R)
    (actual : K → V) (root : V) (route : Fin n → List (K → V)) :
    Finset (Fin n) :=
  univ.filter fun j => ∃ zs, Trace (frozen p es reg) actual (route j) root zs

theorem snapRead_eq {V : Type} {n : ℕ} (ks : List K) (del : K → Prop)
    (rs : List R) (tail : List (Action K E R)) (r : R) (hr : r ∈ rs)
    (actual : K → V) (root : V) (route : Fin n → List (K → V)) :
    snapRead p (multiPartial ks del rs tail) r actual root route =
      readable (fun q => q ∈ ks) del actual root route := by
  have eq : frozen p (multiPartial ks del rs tail) r = (fun q => q ∈ ks ∧ ¬del q) :=
    funext fun q => propext (multi_iff p ks del rs tail r hr q)
  simp only [snapRead, readable, eq]

/-- Root submission multiplicity is retained, including duplicates. -/
theorem multi_cost (ks : List K) (rs : List R) (r : R)
    (tail : List (Action K E R)) :
    cost p (multiBuild ks rs tail) ≤ ks.length + rs.length + cost p tail := by
  have pre : cost p (prep ks ++ rs.map Action.submit) = ks.toFinset.card + rs.length := by
    obtain ⟨hk,he,hu,_⟩ := multi_prefix p ks rs r
    rw [cost_eq, hk, he, U, hu, card_empty, Nat.add_zero]
  exact (cost_append p _ _).trans (by
    rw [pre]
    exact Nat.add_le_add (Nat.add_le_add ks.toFinset_card_le le_rfl) le_rfl)

theorem verified_reads {t : ℕ} (before after : List (Action K E R)) (qs : List K)
    (ok : cost p (before ++ prep qs ++ after) ≤ t) : qs.toFinset.card ≤ t := by
  have h : qs.toFinset ⊆ (log p (before ++ prep qs ++ after)).keys := by
    rw [keys_append,keys_append,(prep_keys p qs).1]
    exact subset_union_right.trans subset_union_left
  exact (card_le_card h).trans ((by
    rw [cost_eq]
    omega : (log p (before ++ prep qs ++ after)).keys.card ≤
       cost p (before ++ prep qs ++ after)).trans ok)

end
end R6.R3
