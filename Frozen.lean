import Ledger

/-!
# Prefix stability, erased-key accounting, and paid simulation

The ledger can be continued with an arbitrary suffix, including receipt
failure, re-entry through a permutation edge, and external registrations.
No condition on the eventual acceptance of the suffix is needed.
-/
namespace R6.R3
open Finset
open scoped Classical
noncomputable section

variable {K E R : Type} (p : Policy K E R)

theorem step_persist {s : Ledger K E R} {r : R} {S : Finset K}
    (h : s.snap r = some S) (a : Action K E R) : (step p s a).snap r = some S := by
  cases a with
  | forward e =>
    by_cases old : e ∈ s.edges
    · simp [step, old, h]
    · cases hs : p.slot s.history e <;> simp [step, old, hs, recognize, register, afterEdge, h]
  | inverse y =>
    by_cases old : p.perm.symm y ∈ s.edges <;> simp [step, old, h, afterEdge]
  | _ => simp [step, register, h]

theorem persist {es : List (Action K E R)} {r : R} {S : Finset K}
    (h : (log p es).snap r = some S) (fs : List (Action K E R)) :
    (log p (es ++ fs)).snap r = some S := by
  induction fs using List.reverseRecOn with
  | nil => simpa using h
  | append_singleton fs a ih =>
    rw [← List.append_assoc, log_snoc]
    exact step_persist p ih a

/-- A new syntactically recognized positive edge freezes the pre-return
compression ledger. The edge is still paid even if the branch is abandoned. -/
theorem fresh_slot (es : List (Action K E R)) (e : E) (r : R)
    (newEdge : e ∉ (log p es).edges)
    (slot : p.slot (log p es).history e = some r) (first : (log p es).snap r = none)
    (tail : List (Action K E R)) :
    (log p (es ++ .forward e :: tail)).snap r = some (log p es).keys := by
  rw [← List.singleton_append, ← List.append_assoc]
  apply persist
  rw [log_snoc]
  simp [step, newEdge, slot, recognize, register, first, afterEdge]

theorem first_submit (es : List (Action K E R)) (r : R)
    (first : (log p es).snap r = none) (tail : List (Action K E R)) :
    (log p (es ++ .submit r :: tail)).snap r = some (log p es).keys := by
  rw [← List.singleton_append, ← List.append_assoc]
  apply persist
  rw [log_snoc]
  simp [step, register, first]

theorem repeated_edge (es : List (Action K E R)) (e : E) :
    log p (es ++ [.forward e, .inverse (p.perm e)]) = log p (es ++ [.forward e]) := by
  have h : p.perm.symm (p.perm e) ∈ (log p (es ++ [.forward e])).edges := by
    rw [log_snoc, edges_step, p.perm.symm_apply_apply]
    exact mem_union.mpr (.inr (mem_singleton_self _))
  change log p (es ++ ([.forward e] ++ [.inverse (p.perm e)])) = _
  rw [← List.append_assoc, log_snoc]
  simp only [step, h, ite_true]

theorem inverse_first (es : List (Action K E R)) (e : E) :
    log p (es ++ [.inverse (p.perm e), .forward e]) = log p (es ++ [.inverse (p.perm e)]) := by
  have h : e ∈ (log p (es ++ [.inverse (p.perm e)])).edges := by
    rw [log_snoc, edges_step]
    simp [edgeSet]
  change log p (es ++ ([.inverse (p.perm e)] ++ [.forward e])) = _
  rw [← List.append_assoc, log_snoc]
  simp only [step, h, ite_true]

def logKeep (del : K → Prop) : Action K E R → Bool
  | .compress k => decide (¬del k)
  | _ => true

def prune (del : K → Prop) (es : List (Action K E R)) := es.filter (logKeep del)

/-- Charge an erased execution directly as a subtrace of its paid execution. -/
theorem prune_cost (del : K → Prop) (es : List (Action K E R)) :
    cost p (prune del es) ≤ cost p es := by
  have subset : (log p (prune del es)).keys ⊆ (log p es).keys ∧
      (log p (prune del es)).edges ⊆ (log p es).edges ∧
      U p (prune del es) ≤ U p es := by
    unfold U prune
    induction es using List.reverseRecOn with
    | nil => simp
    | append_singleton es a ih =>
      rw [List.filter_append, List.filter_cons, List.filter_nil, log_snoc, keys_step,
          edges_step, external_step]
      by_cases ok : logKeep del a = true
      · rw [ite_eq_left ok, log_snoc, keys_step, edges_step, external_step]
        exact ⟨union_subset_union ih.1 (Subset.refl _), union_subset_union ih.2.1
          (Subset.refl _), Nat.add_le_add_right ih.2.2 _⟩
      · rw [ite_eq_right ok, List.append_nil]
        exact ⟨ih.1.trans subset_union_left, ih.2.1.trans subset_union_left,
          ih.2.2.trans (Nat.le_add_right _ _)⟩
  rw [cost_eq, cost_eq]
  exact Nat.add_le_add (Nat.add_le_add (card_le_card subset.1) (card_le_card subset.2.1))
    subset.2.2

def prep (ks : List K) : List (Action K E R) := ks.map Action.compress

def build (ks : List K) (r : R) (tail : List (Action K E R)) : List (Action K E R) :=
  prep ks ++ .submit r :: tail

def partialLog (ks : List K) (del : K → Prop) (r : R) (tail : List (Action K E R)) :=
  build (ks.filter (fun k => decide (¬del k))) r tail

theorem prep_facts (ks : List K) (r : R) :
    (log p (prep ks)).keys = ks.toFinset ∧ (log p (prep ks)).snap r = none := by
  induction ks using List.reverseRecOn with
  | nil => simp [log, prep, initial]
  | append_singleton ks k ih =>
    have h : (prep (ks ++ [k]) : List (Action K E R)) = prep ks ++ [.compress k] := by
      simp [prep]
    rw [h, log_snoc, keys_step, ih.1]
    simp [keySet, step, ih.2]

theorem build_snap (ks : List K) (r : R) (tail : List (Action K E R)) :
    (log p (build ks r tail)).snap r = some ks.toFinset := by
  rw [build, first_submit p _ _ (prep_facts p ks r).2, (prep_facts p ks r).1]

theorem partial_iff (ks : List K) (del : K → Prop) (r : R)
    (tail : List (Action K E R)) (x : K) :
    frozen p (partialLog ks del r tail) r x ↔ x ∈ ks ∧ ¬del x := by
  simp [frozen, partialLog, build_snap]

theorem partial_le (ks : List K) (del : K → Prop) (r : R)
    (tail : List (Action K E R)) :
    cost p (partialLog ks del r tail) ≤ cost p (build ks r tail) := by
  have cut : prune del (prep ks : List (Action K E R)) =
      prep (ks.filter (fun k => decide (¬del k))) := by
    simp [prune,prep,List.filter_map,Function.comp_def,logKeep]
  rw [partialLog, build, build, ← cut]
  have le : (log p (prune del (prep ks))).keys ⊆ (log p (prep ks)).keys := by
    rw [cut, (prep_facts p _ r).1, (prep_facts p _ r).1]
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  have empty (xs : List K) : (log p (prep xs)).edges = ∅ ∧ U p (prep xs) = 0 := by
    unfold U
    induction xs using List.reverseRecOn with
    | nil => simp [log, initial, prep]
    | append_singleton ys y ih =>
      have h : (prep (ys ++ [y]) : List (Action K E R)) = prep ys ++ [.compress y] := by
        simp [prep]
      rw [h, log_snoc]
      simp [step, ih]
  rw [cost_eq, cost_eq, keys_append, keys_append, edges_append, edges_append,
      external_append, external_append, cut, (empty _).1, (empty _).1, (empty _).2, (empty _).2]
  rw [cut] at le
  exact Nat.add_le_add (Nat.add_le_add (card_le_card
    (union_subset_union le (Subset.refl _))) le_rfl) le_rfl

theorem two_le (xs ys : List K) (d f : K → Prop) (r s : R)
    (us vs : List (Action K E R)) {t : ℕ}
    (hx : cost p (build xs r us) ≤ t) (hy : cost p (build ys s vs) ≤ t) :
    cost p (partialLog xs d r us ++ partialLog ys f s vs) ≤ 2*t := by
  rw [show 2*t = t+t by omega]
  exact (cost_append p _ _).trans
    (Nat.add_le_add ((partial_le p xs d r us).trans hx) ((partial_le p ys f s vs).trans hy))



/-- A root list may contain repeated native triples. Every external
submission is charged, even when the first registration is unchanged. -/
def multiBuild (ks : List K) (rs : List R) (tail : List (Action K E R)) :
    List (Action K E R) := prep ks ++ rs.map Action.submit ++ tail

def multiPartial (ks : List K) (del : K → Prop) (rs : List R)
    (tail : List (Action K E R)) :=
  multiBuild (ks.filter (fun k => decide (¬del k))) rs tail

theorem prep_keys (ks : List K) :
    (log p (prep ks)).keys = ks.toFinset ∧ (log p (prep ks)).edges = ∅ ∧
      U p (prep ks) = 0 := by
  unfold U
  induction ks using List.reverseRecOn with
  | nil => simp [log, prep, initial]
  | append_singleton ks k ih =>
    have h : (prep (ks ++ [k]) : List (Action K E R)) = prep ks ++ [.compress k] := by
      simp [prep]
    rw [h, log_snoc]
    simp [step, ih]

theorem multi_prefix (ks : List K) (rs : List R) (r : R) :
    let s := log p (prep ks ++ rs.map Action.submit)
    s.keys = ks.toFinset ∧ s.edges = ∅ ∧ s.external = rs.length ∧
      s.snap r = if r ∈ rs then some ks.toFinset else none := by
  induction rs using List.reverseRecOn with
  | nil =>
    have hx := (prep_keys p ks).2.2
    unfold U at hx
    simp [prep_keys, hx, (prep_facts p ks r).2]
  | append_singleton rs s ih =>
    dsimp only at ih ⊢
    rw [List.map_append, List.map_singleton, ← List.append_assoc, log_snoc]
    by_cases eq : r = s
    · subst s
      by_cases hm : r ∈ rs <;> simp [step,register,ih,hm]
    · by_cases hm : r ∈ rs <;> simp [step,register,ih,hm,eq]

theorem multi_iff (ks : List K) (del : K → Prop) (rs : List R)
    (tail : List (Action K E R)) (r : R) (hr : r ∈ rs) (x : K) :
    frozen p (multiPartial ks del rs tail) r x ↔ x ∈ ks ∧ ¬del x := by
  let left := ks.filter (fun k => decide (¬del k))
  have freeze := (multi_prefix p left rs r).2.2.2
  rw [ite_eq_left hr] at freeze
  have fixed : (log p (multiPartial ks del rs tail)).snap r = some left.toFinset :=
    persist p freeze tail
  simp [frozen, fixed, left]

theorem multi_le (ks : List K) (del : K → Prop) (rs : List R)
    (tail : List (Action K E R)) :
    cost p (multiPartial ks del rs tail) ≤ cost p (multiBuild ks rs tail) := by
  let left := ks.filter (fun k => decide (¬del k))
  have sub : left.toFinset ⊆ ks.toFinset := by
    intro x hx
    exact List.mem_toFinset.mpr (List.mem_filter.mp (List.mem_toFinset.mp hx)).1
  change cost p (multiBuild left rs tail) ≤ _
  simp only [cost_eq, multiBuild, keys_append, edges_append, external_append,
    (prep_keys p left).1, (prep_keys p ks).1, (prep_keys p left).2.1, (prep_keys p ks).2.1,
    (prep_keys p left).2.2, (prep_keys p ks).2.2]
  exact Nat.add_le_add (Nat.add_le_add (card_le_card
    (union_subset_union (union_subset_union sub (Subset.refl _)) (Subset.refl _))) le_rfl) le_rfl

theorem multi_two_le (xs ys : List K) (d f : K → Prop) (rs ss : List R)
    (us vs : List (Action K E R)) {t : ℕ}
    (hx : cost p (multiBuild xs rs us) ≤ t) (hy : cost p (multiBuild ys ss vs) ≤ t) :
    cost p (multiPartial xs d rs us ++ multiPartial ys f ss vs) ≤ 2*t := by
  rw [show 2*t = t+t by omega]
  exact (cost_append p _ _).trans
    (Nat.add_le_add ((multi_le p xs d rs us).trans hx) ((multi_le p ys f ss vs).trans hy))

end
end R6.R3
