import StdCoverage

/-! Compositional proof principle for the ordered prefix list. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

/-- The list occupies slots [s, e), with multiplicity and order retained. -/
structure Slice (k : Loc → Key) (s e : ℕ) (xs : List Key) : Prop where
  size : s + xs.length = e
  get : ∀ j q, xs[j]? = some q → ∃ i : Loc, i.val = s+j ∧ k i = q

namespace Slice
variable {k : Loc → Key} {s t e n : ℕ} {xs ys : List Key}

theorem nil : Slice k s s [] := by
  constructor
  · rfl
  · simp

theorem append (a : Slice k s t xs) (b : Slice k t e ys) :
    Slice k s e (xs ++ ys) := by
  constructor
  · rw [List.length_append,← Nat.add_assoc,a.size,b.size]
  · intro j q hj
    by_cases h : j < xs.length
    · rw [List.getElem?_append_left h] at hj
      exact a.get _ _ hj
    · rw [List.getElem?_append_right (Nat.le_of_not_lt h)] at hj
      obtain ⟨i,hi,hq⟩ := b.get _ _ hj
      exact ⟨i, by rw [hi,← a.size]; omega,hq⟩

theorem one (i : Loc) (q : Key) (hs : i.val = s) (hq : k i = q) :
    Slice k s (s+1) [q] := by
  constructor
  · rfl
  · intro j v hj
    rw [List.getElem?_singleton] at hj
    split at hj
    · rename_i eq
      subst j
      exact ⟨i,hs,hq.trans (Option.some.inj hj)⟩
    · contradiction

theorem overRange (f : ℕ → List Key) (off : ℕ → ℕ)
    (all : ∀ h < n, Slice k (off h) (off (h+1)) (f h)) :
    Slice k (off 0) (off n) ((List.range n).flatMap f) := by
  induction n with
  | zero => rw [List.range_zero,List.flatMap_nil]; exact nil
  | succ n ih =>
    rw [List.range_succ,List.flatMap_append,List.flatMap_singleton]
    exact append (ih fun h hh => all h (by omega)) (all n (by omega))

theorem overFin (f : Fin n → List Key) (off : ℕ → ℕ)
    (all : ∀ h, Slice k (off h.val) (off (h.val+1)) (f h)) :
    Slice k (off 0) (off n) ((List.finRange n).flatMap f) := by
  induction n with
  | zero => rw [List.finRange_zero,List.flatMap_nil]; exact nil
  | succ n ih =>
    rw [List.finRange_succ_last,List.flatMap_append,List.flatMap_singleton,List.flatMap_map]
    exact append (ih _ (fun h => all h.castSucc)) (all (Fin.last n))

theorem mapped (f : ℕ → Key)
    (all : ∀ j < n, ∃ i : Loc, i.val = s+j ∧ k i = f j) :
    Slice k s (s+n) ((List.range n).map f) := by
  constructor
  · rw [List.length_map,List.length_range]
  · intro j q hj
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_map,List.getElem_range]
    rw [List.length_map,List.length_range] at h
    exact all _ h

theorem mappedFin (f : Fin n → Key)
    (all : ∀ j, ∃ i : Loc, i.val = s+j.val ∧ k i = f j) :
    Slice k s (s+n) ((List.finRange n).map f) := by
  constructor
  · rw [List.length_map,List.length_finRange]
  · intro j q hj
    obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hj
    rw [List.getElem_map,List.getElem_finRange]
    exact all ⟨j,by simpa using h⟩

theorem trace (a : Slice k 0 cap xs) :
    xs = List.ofFn (fun i : Fin cap => k ⟨i.val,Nat.lt_trans i.isLt
      (by decide +kernel : cap < N)⟩) := by
  apply List.ext_getElem
  · rw [List.length_ofFn,← a.size,Nat.zero_add]
  · intro i hi _
    obtain ⟨u,hu,eq⟩ := a.get _ _ (List.getElem?_eq_getElem hi)
    rw [List.getElem_ofFn]
    exact eq.symm.trans (congrArg k (Fin.ext (hu.trans (Nat.zero_add _))))

end Slice
end
end R6.R3.StdTree