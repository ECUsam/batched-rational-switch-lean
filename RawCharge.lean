import ByKeyReplay
import PlanCost
/-! The single-view public event with every preliminary read shown.
It agrees with the compressed log representation for every tape, not
merely on tapes satisfying a separation guard. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000
namespace R6.R3.Protocol
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L) (i : Block K) (J : Finset (Fin n))

theorem snapshot_ext (T : ℕ) (a : Hash) (w : View R C E F K k)
    (xs ys : List Event) (same : log (d.pol w.1.1.1.1) xs = log (d.pol w.1.1.1.1) ys) :
    d.snapshotFailure T a w xs ↔ d.snapshotFailure T a w ys := by
  have f : frozen (d.pol w.1.1.1.1) xs = frozen (d.pol w.1.1.1.1) ys := by
    funext r q
    simp only [frozen,same]
  simp only [snapshotFailure,snapRead,f,cost_eq,U,same]

def chargedKey (threshold : ℕ) (z : PairTape R C E F K k) : Prop :=
  let w := d.mixed i J z
  let run := d.replaySim z.1.1.1 z.1.1.2 (d.omitted i J z) z.1.2 z.2
  avoids w.1.2 (d.omitted i J z) (d.driver.prog w) ∧
    d.snapshotFailure threshold z.1.2 w (prep (d.planReads z.1.1.2 i J z.1.2) ++ run.2)

theorem chargedKey_iff (threshold : ℕ) (z : PairTape R C E F K k) :
    d.chargedKey i J threshold z ↔ d.keyFailure i J threshold z := by
  unfold chargedKey keyFailure
  apply and_congr_right
  intro _
  exact d.snapshot_ext threshold z.1.2 (d.mixed i J z) _ _ (d.planRawLog i J z)

variable [Fintype R] [Fintype C] [Fintype E] [Fintype F]

def chargedRisk (threshold : ℕ) := 𝔼 z, armFlag (d.chargedKey i J threshold z)

theorem chargedRisk_eq (threshold : ℕ) :
    d.chargedRisk i J threshold = d.keyRisk i J threshold := by
  unfold chargedRisk keyRisk
  apply expect_congr rfl
  intro z _
  exact congrArg armFlag (propext (d.chargedKey_iff i J threshold z))

theorem singleCharged {threshold : ℕ} (ht : J.card < threshold) :
    hitMass d.honest.good d.honest.access i J ≤ d.chargedRisk i J threshold := by
  rw [d.chargedRisk_eq i J threshold]
  exact d.singleKey i J ht

end
end R6.R3.Protocol
