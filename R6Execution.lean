import BatchedR6
import StdOrder
import EndToEnd

/-! Public entry point. See R6.R3.Standard.{babySnapshot,babyBinding,
koalaSnapshot,koalaBinding} in EndToEnd.lean for the independent theorems. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1400000
namespace R6.R3.Standard
open StdTree
variable {S E F : Type} [Field E] [Field F] {p L : ℕ} (d : Standard S E F p L)

/-- The complete construction list is exactly the initial segment of the causal
address machine, with ordering and repeated accesses preserved on ALL tapes. -/
theorem prefixOrder (w : Trial S E F) :
    d.model.prefixKeys w.2 w.1.2 =
    List.ofFn (fun i : Fin StdTree.cap =>
      (machine (R := Coins S × Unit) (E := E) (k := 16384) d.iv d.model.shape).key
        ⟨i.val,Nat.lt_trans i.isLt (by decide +kernel : StdTree.cap < StdTree.N)⟩ (w.1.1,w.2) w.1.2) :=
  ordered d.iv d.model.shape (w.1.1,w.2) w.1.2 rfl rfl
end R6.R3.Standard