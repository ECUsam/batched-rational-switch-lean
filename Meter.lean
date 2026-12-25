import Execution

/-!
# Metering permutation calls of the native anchor and the verifier

A permutation transcript can only be produced by calls on the forward
and inverse branches. The pre-read of a deterministic verifier records all
its calls in order and returns the prover's original script unchanged.
Replaying the verifier's compression reads then preserves the full ledger.
-/
set_option exponentiation.threshold 2048
namespace R6.R3
open Finset ReaderTree
open scoped Classical
noncomputable section

variable {X : Type} {L : ℕ}

inductive PermTree (X : Type)
  | pure : X → PermTree X
  | forward : Edge → (Edge → PermTree X) → PermTree X
  | inverse : Edge → (Edge → PermTree X) → PermTree X

inductive VerifyTree
  | done : Bool → VerifyTree
  | ask : Key → (Word → VerifyTree) → VerifyTree
  | forward : Edge → (Edge → VerifyTree) → VerifyTree
  | inverse : Edge → (Edge → VerifyTree) → VerifyTree

def compressionKey : Event → Option Key
  | .compress q => some q
  | _ => none

namespace PermTree

def result (p : Rules) : PermTree X → X
  | .pure x => x
  | .forward q f => result p (f (p.perm q))
  | .inverse q f => result p (f (p.perm.symm q))

def trace (p : Rules) : PermTree X → List Event
  | .pure _ => []
  | .forward q f => .forward q :: trace p (f (p.perm q))
  | .inverse q f => .inverse q :: trace p (f (p.perm.symm q))

def runBefore (b : Builder L) : PermTree X → Builder L
  | .pure _ => b
  | .forward q f => .forward q (fun y => runBefore b (f y))
  | .inverse q f => .inverse q (fun y => runBefore b (f y))

theorem runBefore_run (p : Rules) (a : Hash) (b : Builder L) (t : PermTree X) :
    buildRun p a (runBefore b t) = ((buildRun p a b).1, trace p t ++ (buildRun p a b).2) := by
  induction t <;> simp [runBefore, buildRun, trace, prepend, *]

theorem noReads (p : Rules) (t : PermTree X) : (trace p t).filterMap compressionKey = [] := by
  induction t <;> simp only [trace, List.filterMap_nil, List.filterMap_cons,
    compressionKey, *]

def sequence (tailTree : PermTree Unit) : PermTree X → PermTree Unit
  | .pure _ => tailTree
  | .forward q f => .forward q (fun y => sequence tailTree (f y))
  | .inverse q f => .inverse q (fun y => sequence tailTree (f y))

theorem trace_sequence (p : Rules) (tailTree : PermTree Unit) (t : PermTree X) :
    trace p (sequence tailTree t) = trace p t ++ trace p tailTree := by
  induction t <;> simp [trace,sequence, *]

end PermTree

def allPerm : List (PermTree X) → PermTree Unit
  | [] => .pure ()
  | t :: ts => PermTree.sequence (allPerm ts) t

theorem trace_allPerm (p : Rules) (xs : List (PermTree X)) :
    PermTree.trace p (allPerm xs) = xs.flatMap (PermTree.trace p) := by
  induction xs <;> simp [allPerm,PermTree.trace_sequence,PermTree.trace, *]

namespace VerifyTree

def reader (p : Rules) : VerifyTree → ReaderTree Key Word
  | .done ok => .endRun (ok = true)
  | .ask q f => .ask q (fun y => reader p (f y))
  | .forward q f => reader p (f (p.perm q))
  | .inverse q f => reader p (f (p.perm.symm q))

def result (p : Rules) (a : Hash) : VerifyTree → Bool
  | .done ok => ok
  | .ask q f => result p a (f (a q))
  | .forward q f => result p a (f (p.perm q))
  | .inverse q f => result p a (f (p.perm.symm q))

def trace (p : Rules) (a : Hash) : VerifyTree → List Event
  | .done _ => []
  | .ask q f => .compress q :: trace p a (f (a q))
  | .forward q f => .forward q :: trace p a (f (p.perm q))
  | .inverse q f => .inverse q :: trace p a (f (p.perm.symm q))

def preRead (s : Script L) : VerifyTree → Builder L
  | .done _ => .done s
  | .ask q f => .ask q (fun y => preRead s (f y))
  | .forward q f => .forward q (fun y => preRead s (f y))
  | .inverse q f => .inverse q (fun y => preRead s (f y))

theorem preRead_run (p : Rules) (a : Hash) (s : Script L) (t : VerifyTree) :
    buildRun p a (preRead s t) = (s,trace p a t) := by
  induction t <;> simp [preRead,buildRun,trace,prepend, *]

theorem reader_visits (p : Rules) (a : Hash) (t : VerifyTree) :
    visits a (reader p t) = (trace p a t).filterMap compressionKey := by
  induction t <;> simp only [reader,trace,visits,compressionKey,List.filterMap_cons,
    List.filterMap_nil, *]

theorem reader_accepts (p : Rules) (a : Hash) (t : VerifyTree) :
    accepts a (reader p t) ↔ result p a t = true := by
  induction t <;> simp [reader,result,accepts, *]

end VerifyTree

namespace Builder

def suffix (after : Script L → VerifyTree) : Builder L → Builder L
  | .done s => VerifyTree.preRead s (after s)
  | .ask q f => .ask q (fun y => suffix after (f y))
  | .forward q f => .forward q (fun y => suffix after (f y))
  | .inverse q f => .inverse q (fun y => suffix after (f y))
  | .submit z b => .submit z (suffix after b)
  | .abandon b => .abandon (suffix after b)

theorem suffix_run (p : Rules) (a : Hash) (b : Builder L) (after : Script L → VerifyTree) :
    buildRun p a (suffix after b) =
      ((buildRun p a b).1, (buildRun p a b).2 ++ VerifyTree.trace p a (after (buildRun p a b).1)) := by
  induction b <;> simp [suffix,buildRun,VerifyTree.preRead_run,prepend, *]

end Builder

def wrapMeter (before : PermTree X) (builder : Builder L) (after : Script L → VerifyTree) :
    Builder L := PermTree.runBefore (Builder.suffix after builder) before

theorem buildRun_wrapMeter (p : Rules) (a : Hash) (before : PermTree X)
    (builder : Builder L) (after : Script L → VerifyTree) :
    buildRun p a (wrapMeter before builder after) =
    ((buildRun p a builder).1, PermTree.trace p before ++ (buildRun p a builder).2 ++
      VerifyTree.trace p a (after (buildRun p a builder).1)) := by
  rw [wrapMeter, PermTree.runBefore_run, Builder.suffix_run,List.append_assoc]

private theorem logged (p : Rules) (es : List Event) (q : Key)
    (h : q ∈ es.filterMap compressionKey) : q ∈ (log p es).keys := by
  obtain ⟨e,he,hq⟩ := List.mem_filterMap.mp h
  have eq : e = .compress q := by cases e <;> simp_all [compressionKey]
  subst e
  obtain ⟨xs,ys,eq⟩ := List.mem_iff_append.mp he
  have heq : es = (xs ++ [.compress q]) ++ ys := by simp [eq]
  rw [heq,keys_append,log_snoc,keys_step]
  simp [keySet]

private theorem rightKey {K E R : Type} (p : Policy K E R) (es fs : List (Action K E R))
    (q : K) (h : q ∈ (log p fs).keys) : q ∈ (log p (es ++ fs)).keys := by
  rw [keys_append]
  exact Finset.mem_union.mpr (Or.inr h)

private theorem replayed {K E R : Type} (p : Policy K E R) (es : List (Action K E R))
    (ks : List K)
    (sub : ∀ q ∈ ks, q ∈ (log p es).keys) :
    log p (es ++ prep ks) = log p es := by
  induction ks using List.reverseRecOn with
  | nil => simp [prep]
  | append_singleton ks q ih =>
    have seen := sub q (by simp)
    have old := ih (fun r hr => sub r (List.mem_append_left _ hr))
    rw [show prep (E := E) (R := R) (ks ++ [q]) = prep ks ++ [.compress q] by
          simp [prep], ← List.append_assoc, log_snoc, old, step, Finset.insert_eq_of_mem seen]

namespace VerifyTree

theorem reader_log (p : Rules) (a : Hash) (pre : List Event) (t : VerifyTree) :
    log p (pre ++ trace p a t ++ prep (visits a (reader p t))) =
      log p (pre ++ trace p a t) := by
  rw [reader_visits]
  apply replayed
  intro q hq
  exact rightKey p _ _ _ (logged p _ q hq)

theorem reader_cost (p : Rules) (a : Hash) (pre : List Event) (t : VerifyTree) :
    cost p (pre ++ trace p a t ++ prep (visits a (reader p t))) =
      cost p (pre ++ trace p a t) := by
  rw [cost_eq,cost_eq,U,U,reader_log]

end VerifyTree
end
end R6.R3
