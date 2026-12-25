import Instance
import StdCoverage
import KernelDraw

/-! Observable verification and metering. Replaying the deterministic check
uses its exact permutation transcript, including inverse queries. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1000000
namespace R6.R3
open ReaderTree
open scoped Classical
noncomputable section

theorem VerifyTree.synchronized (p : Rules) (a b : Hash) (del : Key → Prop)
    (same : ∀ q, ¬del q → a q = b q) (t : VerifyTree) (ok : avoids a del (t.reader p)) :
    t.trace p a = t.trace p b ∧ t.result p a = t.result p b := by
  induction t with
  | done _ => exact ⟨rfl,rfl⟩
  | ask q f ih =>
    rw [reader,avoids] at ok
    obtain ⟨h,g⟩ := ih (a q) ok.2
    simp only [trace,result,← same q ok.1,h,g,and_self]
  | forward q f ih =>
    obtain ⟨h,g⟩ := ih (p.perm q) ok
    simp only [trace,result,h,g,and_self]
  | inverse q f ih =>
    obtain ⟨h,g⟩ := ih (p.perm.symm q) ok
    simp only [trace,result,h,g,and_self]

namespace Standard
variable {S E F : Type} [Field E] [Field F] {p L : ℕ} (d : Standard S E F p L)
abbrev Trial (S E F : Type) := View (Coins S) Unit E F 128 16384
variable (w : Trial S E F)

def submission :=
  buildRun (d.policy w.1.1.1.1) w.1.2
    (d.prove w.1.1.1.1.1 w.1.1.2 w.2 (d.model.publicData w)
      ((d.model.prefixKeys w.2 w.1.2).map fun q => (q,w.1.2 q)))

def verifier := d.check w.1.1.1.1.1 w.1.1.2 (d.model.publicData w,(d.submission w).1)

def anchors := ((List.finRange 128).map fun i =>
  d.weights w.1.1.1.1.1 (d.model.publicData w i).1).flatMap (PermTree.trace (d.policy w.1.1.1.1))

def transcript : List Event :=
  multiBuild (d.model.prefixKeys w.2 w.1.2) (d.model.regs w.2 w.1.2)
    (d.anchors w ++ (d.submission w).2 ++ (d.verifier w).trace (d.policy w.1.1.1.1) w.1.2)

theorem issued : d.model.built w =
    ((d.submission w).1, d.anchors w ++ (d.submission w).2 ++
      (d.verifier w).trace (d.policy w.1.1.1.1) w.1.2) := by
  unfold Protocol.built
  change buildRun (d.policy w.1.1.1.1) w.1.2 (wrapMeter
    (d.before w.1.1.1.1.1 (d.model.publicData w))
    (d.prove w.1.1.1.1.1 w.1.1.2 w.2 (d.model.publicData w)
      ((d.model.prefixKeys w.2 w.1.2).map fun q => (q,w.1.2 q)))
    (fun s => d.check w.1.1.1.1.1 w.1.1.2 (d.model.publicData w,s))) = _
  rw [buildRun_wrapMeter,before,trace_allPerm]
  rfl

theorem program : d.model.driver.prog w = (d.verifier w).reader (d.policy w.1.1.1.1) := by
  change (d.check w.1.1.1.1.1 w.1.1.2 (d.model.publicData w,(d.model.built w).1)).reader
    (d.policy w.1.1.1.1) = _
  rw [d.issued]
  rfl

theorem paidLog :
    log (d.policy w.1.1.1.1) (d.model.paid w) = log (d.policy w.1.1.1.1) (d.transcript w) := by
  rw [Protocol.paid,d.issued,d.program]
  simp only [transcript,multiBuild, ← List.append_assoc]
  exact VerifyTree.reader_log _ _ _ _

theorem accepts_iff :
    d.model.honest.accept w ↔
    (d.verifier w).result (d.policy w.1.1.1.1) w.1.2 = true ∧
    cost (d.policy w.1.1.1.1) (d.transcript w) ≤ 2^40 := by
  change accepts w.1.2 (d.model.driver.prog w) ∧
    cost (d.policy w.1.1.1.1) (d.model.paid w) ≤ 2^40 ↔ _
  rw [d.program,VerifyTree.reader_accepts,cost_eq,cost_eq,U,U,d.paidLog]

theorem replayCheck (a : Hash) (del : Key → Prop) (same : ∀ q, ¬del q → w.1.2 q = a q)
    (ok : avoids w.1.2 del (d.model.driver.prog w)) :
    (d.verifier w).trace (d.policy w.1.1.1.1) w.1.2 =
      (d.verifier w).trace (d.policy w.1.1.1.1) a ∧
    (d.verifier w).result (d.policy w.1.1.1.1) w.1.2 =
      (d.verifier w).result (d.policy w.1.1.1.1) a := by
  rw [d.program] at ok
  exact VerifyTree.synchronized _ _ _ _ same _ ok

end Standard
end
end R6.R3