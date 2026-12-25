import Execution
import SnapshotSim

/-!
# Paid simulation on a public table with designated private cells

The setup and tree-building log and the prover's adaptive compression
queries omit private reads. The verifier always reads the actual table,
including any private coordinates it reaches. Only equality of visited
lists is needed for the one-view budget. Two accepted views are joined
in one ledger, with their external root submissions counted separately.
-/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
namespace R6.R3
open Finset ReaderTree FrozenLog
open scoped Classical
noncomputable section

/-- Execute the next command. A private response branches the builder
just like any response but does not make a compression call. -/
def runMasked {L : ℕ} (p : Rules) (actual replies : Hash) (del : Key → Prop) :
    Builder L → Script L × List Event
  | .done s => (s,[])
  | .ask q f => if del q then runMasked p actual replies del (f (replies q))
      else prepend (.compress q) (runMasked p actual replies del (f (actual q)))
  | .forward q f => prepend (.forward q) (runMasked p actual replies del (f (p.perm q)))
  | .inverse q f => prepend (.inverse q) (runMasked p actual replies del (f (p.perm.symm q)))
  | .submit z f => prepend (.submit z) (runMasked p actual replies del f)
  | .abandon f => prepend .abandon (runMasked p actual replies del f)

/-- The statement is joint in the returned script and ordered transcript,
and applies to each continuation, even one following an abandoned branch. -/
theorem runMasked_eq {L : ℕ} (p : Rules) (actual replies : Hash) (del : Key → Prop)
    (b : Builder L) :
    runMasked p actual replies del b =
      ((buildRun p (localResponses actual replies del) b).1,
       prune del (buildRun p (localResponses actual replies del) b).2) := by
  induction b with
  | done s => rfl
  | ask q f ih =>
    by_cases h : del q <;> simp [runMasked,buildRun,prepend,prune,logKeep,localResponses,h,ih]
  | forward q f ih | inverse q f ih =>
    simp [runMasked,buildRun,prepend,prune,List.filter_cons,logKeep,ih]
  | abandon f ih | submit _ f ih =>
    simp [runMasked,buildRun,prepend,prune,List.filter_cons,logKeep,ih]

/-- Pruning is monotone for the joint ledger, including calls repeated
in the prefix or verifier suffix. -/
theorem prune_middle {A B R : Type} (p : Policy A B R) (del : A → Prop)
    (xs ys zs : List (Action A B R)) :
    cost p (xs ++ (prune del ys ++ zs)) ≤ cost p (xs ++ (ys ++ zs)) := by
  have sub : (log p (prune del ys)).keys ⊆ (log p ys).keys ∧
      (log p (prune del ys)).edges ⊆ (log p ys).edges ∧
      U p (prune del ys) ≤ U p ys := by
    unfold U prune
    induction ys using List.reverseRecOn with
    | nil => simp
    | append_singleton ys e ih =>
      rw [List.filter_append, List.filter_cons, List.filter_nil, log_snoc, keys_step,
          edges_step, external_step]
      by_cases ok : logKeep del e = true
      · rw [ite_eq_left ok, log_snoc, keys_step, edges_step, external_step]
        exact ⟨union_subset_union ih.1 (Subset.refl _), union_subset_union ih.2.1
          (Subset.refl _), Nat.add_le_add_right ih.2.2 _⟩
      · rw [ite_eq_right ok, List.append_nil]
        exact ⟨ih.1.trans subset_union_left, ih.2.1.trans subset_union_left,
          ih.2.2.trans (Nat.le_add_right _ _)⟩
  simp only [cost_eq,keys_append,edges_append,external_append]
  exact Nat.add_le_add (Nat.add_le_add
    (card_le_card (union_subset_union (Subset.refl _) (union_subset_union sub.1 (Subset.refl _))))
    (card_le_card (union_subset_union (Subset.refl _) (union_subset_union sub.2.1 (Subset.refl _)))))
    (Nat.add_le_add le_rfl (Nat.add_le_add sub.2.2 le_rfl))

namespace Protocol
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L)

def simulated (w : View R C E F K k) (del : Key → Prop) (actual : Hash) :=
  multiPartial (d.prefixKeys w.2 w.1.2) del (d.regs w.2 w.1.2)
    (prune del (d.built w).2 ++ prep (visits actual (d.driver.prog w)))

theorem simCost (w : View R C E F K k) (del : Key → Prop) (actual : Hash)
    (hv : visits w.1.2 (d.driver.prog w) = visits actual (d.driver.prog w))
    (ok : d.honest.accept w) : cost (d.pol w.1.1.1.1) (d.simulated w del actual) ≤ V := by
  rw [simulated, ← hv]
  refine (multi_le _ _ _ _ _).trans (le_trans ?_ ok.2)
  exact prune_middle _ _ _ _ _

theorem simSubmitted (w : View R C E F K k) (del : Key → Prop) (actual : Hash)
    (r : Word) (hr : r ∈ d.regs w.2 w.1.2) :
    .submit r ∈ d.simulated w del actual :=
  List.mem_append.mpr (.inl (List.mem_append.mpr (.inr
      (List.mem_map.mpr ⟨r,hr,rfl⟩))))

theorem simReg (w : View R C E F K k) (del : Key → Prop) (actual : Hash) (j : Fin K) :
    d.dig w.2 w.1.2 j ∈ directory (log (d.pol w.1.1.1.1) (d.simulated w del actual)) :=
  submitted_mem _ _ _ (d.simSubmitted w del actual _ (d.member _ _ j))

theorem simPairAll (w y : View R C E F K k) (del del' : Key → Prop) (actual : Hash)
    (polEq : d.pol w.1.1.1.1 = d.pol y.1.1.1.1)
    (h1 : cost (d.pol w.1.1.1.1) (d.simulated w del actual) ≤ V)
    (h2 : cost (d.pol y.1.1.1.1) (d.simulated y del' actual) ≤ V) :
    cost (d.pol w.1.1.1.1) (d.simulated w del actual ++ d.simulated y del' actual) ≤ 2*V ∧
    ∀ r ∈ d.regs w.2 w.1.2 ++ d.regs y.2 y.1.2, r ∈ directory
      (log (d.pol w.1.1.1.1) (d.simulated w del actual ++ d.simulated y del' actual)) := by
  rw [← polEq] at h2
  refine ⟨(cost_append _ _ _).trans ((Nat.add_le_add h1 h2).trans (by omega)), ?_⟩
  intro r hr
  apply submitted_mem
  apply List.mem_append.mpr
  exact (List.mem_append.mp hr).imp (d.simSubmitted w del actual r)
    (d.simSubmitted y del' actual r)

theorem simPair (w y : View R C E F K k) (del del' : Key → Prop) (actual : Hash)
    (polEq : d.pol w.1.1.1.1 = d.pol y.1.1.1.1)
    (h1 : cost (d.pol w.1.1.1.1) (d.simulated w del actual) ≤ V)
    (h2 : cost (d.pol y.1.1.1.1) (d.simulated y del' actual) ≤ V) :
    cost (d.pol w.1.1.1.1) (d.simulated w del actual ++ d.simulated y del' actual) ≤ 2*V ∧
    ∀ j, d.dig w.2 w.1.2 j ∈ directory
      (log (d.pol w.1.1.1.1) (d.simulated w del actual ++ d.simulated y del' actual)) := by
  obtain ⟨c,m⟩ := d.simPairAll w y del del' actual polEq h1 h2
  exact ⟨c,fun j => m _ (List.mem_append.mpr (.inl (d.member _ _ j)))⟩

end Protocol
end
end R6.R3
