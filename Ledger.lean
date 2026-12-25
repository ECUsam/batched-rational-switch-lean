import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Data.Finset.Image

/-!
# R3 ordered replay ledger

K is a raw compression input (state and block). E is the permutation input
space. R identifies a root by its native shape and digest. The slot parser
sees the previously exposed normalized permutation inputs in reverse order;
the returning edge has not yet been made visible when the parser runs.
-/

namespace R6.R3
open Finset
open scoped Classical
noncomputable section

inductive Action (K E R : Type) where
  | compress (key : K)
  | forward (input : E)
  | inverse (output : E)
  | submit (root : R)
  | abandon

structure Policy (K E R : Type) where
  perm : E ≃ E
  slot : List E → E → Option R
  work : K → Prop

structure Ledger (K E R : Type) where
  keys : Finset K
  edges : Finset E
  history : List E
  external : ℕ
  snap : R → Option (Finset K)

variable {K E R : Type}

def initial : Ledger K E R :=
  ⟨∅, ∅, [], 0, fun _ => none⟩

def register (s : Ledger K E R) (r : R) : Ledger K E R :=
  {s with snap := fun q => if q = r ∧ s.snap q = none then some s.keys else s.snap q}

def recognize (s : Ledger K E R) (o : Option R) : Ledger K E R :=
  match o with
  | none => s
  | some r => register s r

def afterEdge (s : Ledger K E R) (e : E) : Ledger K E R :=
  {s with edges := insert e s.edges, history := e :: s.history}

def step (p : Policy K E R) (s : Ledger K E R) : Action K E R → Ledger K E R
  | .compress k => {s with keys := insert k s.keys}
  | .forward e => if e ∈ s.edges then s
      else afterEdge (recognize s (p.slot s.history e)) e
  | .inverse y => let e := p.perm.symm y
                  if e ∈ s.edges then s else afterEdge s e
  | .submit r => register {s with external := s.external+1} r
  | .abandon => s

def log (p : Policy K E R) (es : List (Action K E R)) : Ledger K E R :=
  es.foldl (step p) initial

def frozen (p : Policy K E R) (es : List (Action K E R)) (r : R) (x : K) : Prop :=
  ∃ S, (log p es).snap r = some S ∧ x ∈ S

def M (p : Policy K E R) (es : List (Action K E R)) :=
  ((log p es).keys.filter (fun k => ¬p.work k)).card

def D (p : Policy K E R) (es : List (Action K E R)) :=
  ((log p es).keys.filter p.work).card

def P (p : Policy K E R) (es : List (Action K E R)) := (log p es).edges.card

def U (p : Policy K E R) (es : List (Action K E R)) := (log p es).external

def cost (p : Policy K E R) (es : List (Action K E R)) :=
  M p es + D p es + P p es + U p es

variable (p : Policy K E R)

theorem compression_partition (es : List (Action K E R)) :
    M p es + D p es = (log p es).keys.card := by
  rw [add_comm]
  exact card_filter_add_card_filter_not p.work

def keySet : Action K E R → Finset K
  | .compress k => {k}
  | _ => ∅

def edgeSet : Action K E R → Finset E
  | .forward e => {e}
  | .inverse y => {p.perm.symm y}
  | _ => ∅

def submits : Action K E R → ℕ
  | .submit _ => 1
  | _ => 0

theorem keys_step (s : Ledger K E R) (a : Action K E R) :
    (step p s a).keys = s.keys ∪ keySet a := by
  cases a with
  | forward e => cases h : p.slot s.history e <;>
      simp [step, keySet, h, afterEdge, recognize, register] <;> split <;> rfl
  | inverse y => simp [step, keySet, afterEdge]; split <;> rfl
  | _ => simp [step, keySet, register]

theorem edges_step (s : Ledger K E R) (a : Action K E R) :
    (step p s a).edges = s.edges ∪ edgeSet p a := by
  cases a with
  | forward e =>
    by_cases h : e ∈ s.edges
    · simp [step, h, edgeSet]
    · cases hi : p.slot s.history e <;> simp [step, hi, h, edgeSet, recognize, register, afterEdge]
  | inverse y =>
    by_cases h : p.perm.symm y ∈ s.edges <;> simp [step, h, edgeSet, afterEdge]
  | _ => simp [step, edgeSet, register]

theorem external_step (s : Ledger K E R) (a : Action K E R) :
    (step p s a).external = s.external + submits a := by
  cases a with
  | forward e => cases h : p.slot s.history e <;>
      simp [step, submits, h, afterEdge, recognize, register] <;> split <;> rfl
  | inverse y => simp [step, submits, afterEdge]; split <;> rfl
  | _ => simp [step, submits, register]

theorem log_snoc (es : List (Action K E R)) (a : Action K E R) :
    log p (es ++ [a]) = step p (log p es) a := by simp [log]

theorem keys_append (es fs : List (Action K E R)) :
    (log p (es ++ fs)).keys = (log p es).keys ∪ (log p fs).keys := by
  induction fs using List.reverseRecOn with
  | nil => simp [log, initial]
  | append_singleton fs a ih =>
    rw [← List.append_assoc, log_snoc, log_snoc, keys_step, keys_step, ih, union_assoc]

theorem edges_append (es fs : List (Action K E R)) :
    (log p (es ++ fs)).edges = (log p es).edges ∪ (log p fs).edges := by
  induction fs using List.reverseRecOn with
  | nil => simp [log, initial]
  | append_singleton fs a ih =>
    rw [← List.append_assoc, log_snoc, log_snoc, edges_step, edges_step, ih, union_assoc]

theorem external_append (es fs : List (Action K E R)) :
    U p (es ++ fs) = U p es + U p fs := by
  unfold U
  induction fs using List.reverseRecOn with
  | nil => simp [log, initial]
  | append_singleton fs a ih =>
    rw [← List.append_assoc, log_snoc, log_snoc, external_step, external_step, ih, Nat.add_assoc]

theorem cost_eq (es : List (Action K E R)) :
    cost p es = (log p es).keys.card + (log p es).edges.card + U p es := by
  rw [cost, compression_partition, P]

theorem cost_append (es fs : List (Action K E R)) :
    cost p (es ++ fs) ≤ cost p es + cost p fs := by
  rw [cost_eq, cost_eq, cost_eq, keys_append, edges_append, external_append]
  have hc := card_union_le (log p es).keys (log p fs).keys
  have hp := card_union_le (log p es).edges (log p fs).edges
  omega

theorem cost_prefix (es fs : List (Action K E R)) :
    cost p es ≤ cost p (es ++ fs) := by
  rw [cost_eq, cost_eq, keys_append, edges_append, external_append]
  have hc := card_le_card (show (log p es).keys ⊆ (log p es).keys ∪ (log p fs).keys from
    subset_union_left)
  have hp := card_le_card (show (log p es).edges ⊆ (log p es).edges ∪ (log p fs).edges from
    subset_union_left)
  omega

/-- The event which stops the run is included in the charged prefix. -/
theorem stopped {t : ℕ} (es : List (Action K E R)) (a : Action K E R)
    (fs : List (Action K E R)) (h : cost p (es ++ a :: fs) ≤ t) :
    cost p (es ++ [a]) ≤ t := by
  apply (cost_prefix p _ fs).trans
  simpa only [List.append_assoc, List.singleton_append] using h

end
end R6.R3
