import Swap
import BudgetSim
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000
namespace R6.R3.Protocol
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
  (d : Protocol R C E F p K n k V L)
  (i : Block K) (J : Finset (Fin n))

def events (w : View R C E F K k) (h : Spare n Word) :=
  let y := d.ideal i J w h
  d.simulated y (d.erased i J y) w.1.2

/-- The public game checks a budgeted transcript, acceptance and the first
registration of an actual root. No ideal-table cleanliness test occurs here. -/
def snapshotFailure (threshold : ℕ) (a : Hash) (y : View R C E F K k) (es : List Event) : Prop :=
  let pol := d.pol y.1.1.1.1
  cost pol es ≤ V ∧ accepts a (d.driver.prog y) ∧
  ∃ j, d.dig y.2 y.1.2 j ∈ directory (log pol es) ∧
    (snapRead pol es (d.dig y.2 y.1.2 j) a (d.dig y.2 y.1.2 j)
      (Merkle.route (n := n) d.height)).card < threshold

theorem singleBudget (w : View R C E F K k) (h : Spare n Word) (ok : d.pass i J w h) :
    cost (d.pol w.1.1.1.1) (d.events i J w h) ≤ V :=
  d.simCost (d.ideal i J w h) (d.erased i J (d.ideal i J w h)) w.1.2 (d.replayed i J w h ok).2 ok.2.1.1

end
end R6.R3.Protocol
