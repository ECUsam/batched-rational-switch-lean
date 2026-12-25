import Pair
import PlanCost
/-!
# Two actual builder runs and one public ledger

Both arms use sites computed from the public table and the same private
label-indexed replies. The pre-reads of the second arm take place after
the first arm. They are absorbed in that arm's own retained prefix,
without assuming independence, disjointness or a reset of the ledger.
-/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1500000
namespace R6.R3
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section

variable {A B T : Type} (p : Policy A B T)

theorem log_continue {es fs : List (Action A B T)} (eq : log p es = log p fs)
    (tail : List (Action A B T)) : log p (es ++ tail) = log p (fs ++ tail) := by
  unfold log at *
  rw [List.foldl_append,List.foldl_append,eq]

theorem prep_at (ctx : List (Action A B T)) (ks : List A) :
    log p (ctx ++ prep ks) = {log p ctx with keys := (log p ctx).keys ∪ ks.toFinset} := by
  induction ks using List.reverseRecOn with
  | nil => simp [prep]
  | append_singleton ks k ih =>
    have eq : (prep (ks ++ [k]) : List (Action A B T)) = prep ks ++ [.compress k] := by
      simp [prep]
    rw [eq,← List.append_assoc,log_snoc,ih]
    simp [step]

theorem extra_at (ctx : List (Action A B T)) (xs ks : List A) (del : A → Prop)
    (rs : List T) (tail : List (Action A B T)) (sub : ∀ q ∈ xs, q ∈ ks ∧ ¬del q) :
    log p (ctx ++ (prep xs ++ multiPartial ks del rs tail)) =
      log p (ctx ++ multiPartial ks del rs tail) := by
  let ys := ks.filter (fun q => decide (¬del q))
  have sub' : xs.toFinset ⊆ ys.toFinset := by
    intro q hq
    obtain ⟨a,b⟩ := sub q (List.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨a,decide_eq_true b⟩)
  have pre : log p (ctx ++ prep xs ++ prep ys) = log p (ctx ++ prep ys) := by
    rw [prep_at,prep_at,prep_at,union_assoc,union_eq_right.mpr sub']
  simp only [multiPartial,multiBuild,← List.append_assoc]
  exact log_continue p (log_continue p pre _) _

theorem cost_of_log {es fs : List (Action A B T)} (eq : log p es = log p fs) :
    cost p es = cost p fs := by
  rw [cost_eq,cost_eq,U,U,eq]

namespace Protocol
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L) (i : Block K) (J : Finset (Fin n))

def responseAt (site : Fin n → Key) (h : Spare n Word) (q : Key) : Word :=
  if hq : removed J site q then h hq.choose else 0

omit [NeZero n] in
theorem response_mix (site : Fin n → Key) (a : Hash) (h : Spare n Word) :
    localResponses a (responseAt J site h) (removed J site) = patched J site a h := by
  funext q
  by_cases hq : removed J site q <;> simp [localResponses,responseAt,patched,hq]

def labelReplay (w : View R C E F K k) (h : Spare n Word) : Script L × List Event :=
  let site := (d.shape.schedule w.2 i).site w.1.2
  let run := d.replaySim w.1.1 w.2 (removed J site) w.1.2 (responseAt J site h)
  (run.1,prep (d.planReads w.2 i J w.1.2) ++ run.2)

theorem labelReplay_eq (w : View R C E F K k) (h : Spare n Word)
    (ready : (d.shape.schedule w.2 i).ready J w.1.2) :
    d.labelReplay i J w h =
      ((d.built (d.ideal i J w h)).1,prep (d.planReads w.2 i J w.1.2) ++ d.events i J w h) := by
  let site := (d.shape.schedule w.2 i).site w.1.2
  have eq := d.simReplay (d.ideal i J w h) (removed J site) w.1.2 (responseAt J site h)
    (response_mix J site w.1.2 h)
  have de : d.erased i J (d.ideal i J w h) = removed J site :=
    congrArg (removed J) (Schedule.unchanged J w.1.2 h (d.shape.schedule w.2 i) ready).1
  unfold labelReplay events
  dsimp only
  rw [de]
  have he := congrArg (fun u : Script L × List Event =>
    (u.1,prep (d.planReads w.2 i J w.1.2) ++ u.2)) eq
  exact he

theorem labelLog (w : View R C E F K k) (h : Spare n Word)
    (ready : (d.shape.schedule w.2 i).ready J w.1.2) (pol : Rules) (ctx : List Event) :
    log pol (ctx ++ (d.labelReplay i J w h).2) = log pol (ctx ++ d.events i J w h) := by
  rw [d.labelReplay_eq i J w h ready]
  apply extra_at
  have sub := (d.planLabel w.2 i J w.1.2 h ready).2
  have de : d.erased i J (d.ideal i J w h) =
      removed J ((d.shape.schedule w.2 i).site w.1.2) :=
    congrArg (removed J) (Schedule.unchanged J w.1.2 h (d.shape.schedule w.2 i) ready).1
  rw [de]
  exact sub

theorem pairLog (w z : View R C E F K k) (h : Spare n Word)
    (hw : (d.shape.schedule w.2 i).ready J w.1.2)
    (hz : (d.shape.schedule z.2 i).ready J z.1.2) (pol : Rules) :
    log pol ((d.labelReplay i J w h).2 ++ (d.labelReplay i J z h).2) =
      log pol (d.events i J w h ++ d.events i J z h) := by
  have first := d.labelLog i J w h hw pol []
  simp only [List.nil_append] at first
  rw [log_continue pol first,d.labelLog i J z h hz pol]

theorem pairAccounting (w z : View R C E F K k) (h : Spare n Word)
    (hw : (d.shape.schedule w.2 i).ready J w.1.2)
    (hz : (d.shape.schedule z.2 i).ready J z.1.2) (pol : Rules) :
    let es := (d.labelReplay i J w h).2 ++ (d.labelReplay i J z h).2
    let fs := d.events i J w h ++ d.events i J z h
    (d.labelReplay i J w h).1 = (d.built (d.ideal i J w h)).1 ∧
    (d.labelReplay i J z h).1 = (d.built (d.ideal i J z h)).1 ∧
    (log pol es).edges = (log pol fs).edges ∧ U pol es = U pol fs ∧
    cost pol es = cost pol fs ∧ directory (log pol es) = directory (log pol fs) := by
  have eq := d.pairLog i J w z h hw hz pol
  refine ⟨by rw [d.labelReplay_eq i J w h hw],
    by rw [d.labelReplay_eq i J z h hz],congrArg Ledger.edges eq,
    congrArg Ledger.external eq,cost_of_log pol eq,congrArg directory eq⟩

variable (v : Shared R F n k i)

def paidPaired (x y : OneBand F k) (u : Pt E) (c b : C) :=
  let w := source i v x u c
  let z := source i v y u b
  let h := v.1.2.2
  ((d.shape.schedule w.2 i).ready J v.1.2.1 ∧ (d.shape.schedule z.2 i).ready J v.1.2.1) ∧
  (d.synced i J w h ∧ d.synced i J z h) ∧
  d.bindingFailure v.1.2.1 (d.ideal i J w h) (d.ideal i J z h)
    ((d.labelReplay i J w h).2 ++ (d.labelReplay i J z h).2)

theorem paidPaired_iff (x y : OneBand F k) (u : Pt E) (c b : C) :
    d.paidPaired i J v x y u c b ↔
      ((d.shape.schedule (source i v x u c).2 i).ready J v.1.2.1 ∧
       (d.shape.schedule (source i v y u b).2 i).ready J v.1.2.1) ∧
      d.paired i J v x y u c b := by
  unfold paidPaired paired
  apply and_congr_right
  intro h
  have eq := d.pairLog i J (source i v x u c) (source i v y u b) v.1.2.2 h.1 h.2 (d.pol v.1.1)
  have congr (w z : View R C E F K k) (r : Hash) (es fs : List Event)
      (same : log (d.pol w.1.1.1.1) es = log (d.pol w.1.1.1.1) fs) :
      d.bindingFailure r w z es ↔ d.bindingFailure r w z fs := by
    simp only [bindingFailure,cost_of_log _ same,same]
  exact and_congr Iff.rfl (congr _ _ _ _ _ eq)

end Protocol
end
end R6.R3
