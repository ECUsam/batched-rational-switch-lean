import Execution
import ForestPrefix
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
variable [Fintype R] [Fintype C] [Fintype E] [Fintype F] [Nonempty R] [Nonempty C]
variable {δ : ℚ} {A : ℕ}

abbrev Layout (A : ℕ) := ForestPrefix d.driver d.setup d.cfg d.height A

def complete (δ : ℚ) : Prop :=
  1-δ ≤ 𝔼 w, if d.honest.accept w then (1:ℚ) else 0

def honestPrefix (layout : d.Layout A) (card : Fintype.card F = p)
    (hc : d.complete δ) : Batch.HonestPrefix d.driver.batch δ :=
  (layout.toNative d.init (fun _ => Iff.rfl)).toRealization.honest card (by
    refine le_trans hc ?_
    apply expect_le_expect
    intro w _
    by_cases h : d.honest.accept w
    · rw [ite_eq_left h,ite_eq_left (d.budgetReads w h)]
    · rw [ite_eq_right h]
      split <;> simp)

def admissible (layout : d.Layout A) (card : Fintype.card F = p)
    (hc : d.complete δ) (hk : 0 < k) : Honest d.honest p δ where
  size := card
  complete := hc
  clean := ((d.honestPrefix layout card hc).conditions hk).admitRun.clean
end
end R6.R3.Protocol