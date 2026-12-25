import SnapshotBound
import StdForest
import LeafBytes
import Anchors
import Meter
import RawCharge
import Mathlib.Data.Fintype.Perm

/-! Standard first-batch interface. For each public random seed and independent
permutation, both anchor computations and deterministic verification are
charged. Seed-dependent programs do not receive either oracle as a value. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1300000
namespace R6.R3
open scoped Classical BigOperators
noncomputable section
abbrev Coins (S : Type) := S × Equiv.Perm Edge

structure Standard (S E F : Type) [Field E] [Field F] (p L : ℕ) where
  small : p ≤ 2^31
  digits : F ≃ Fin p
  lift : F →+* E
  coords : E ≃+ (Fin 6 → F)
  s : E
  points : Fin 131072 ↪ F
  iv : Word
  slot : S → List Edge → Edge → Option Word
  work : S → Key → Prop
  weights : S → Word → PermTree (Fin 2 → AnchorWeights E 16384)
  prove : S → Pt E → Msg F 128 16384 → Public 128 p → List (Key × Word) → Builder L
  check : S → Pt E → Input 128 p L → VerifyTree

namespace Standard
variable {S E F : Type} [Field E] [Field F] {p L : ℕ} (d : Standard S E F p L)
def policy (r : Coins S) : Rules := ⟨r.2,d.slot r.1,d.work r.1⟩
def six : E ↪ (Fin 6 → Fin p) where
  toFun x j := d.digits (d.coords x j)
  inj' := fun _ _ h => d.coords.injective (funext fun j => d.digits.injective (congrFun h j))
def before (s : S) (pub : Public 128 p) :=
  allPerm ((List.finRange 128).map fun i => d.weights s (pub i).1)
def model : Protocol.Standard128 (Coins S) Unit E F p L where
  small := d.small
  shape := ⟨d.points,d.points.injective,StdTree.init d.iv (StdTree.start 0),
    StdTree.masks,leafPack d.digits.toEmbedding d.small⟩
  height := 17
  exactHeight := by decide +kernel
  setup := StdTree.setup d.iv
  init := StdTree.early d.iv 0
  params := StdTree.params d.iv
  pol := d.policy
  anchor := nativeAnchor d.lift.toAddMonoidHom d.coords.toAddMonoidHom d.s
    (fun r w => PermTree.result (d.policy r) (d.weights r.1 w))
  encode := nativeEncode ⟨d.lift,d.lift.injective⟩
  wire := nativeWire d.digits.toEmbedding d.six
  prover r u m pub keys := wrapMeter (d.before r.1 pub) (d.prove r.1 u m pub keys)
    (fun proof => d.check r.1 u (pub,proof))
  verify r _ u input := VerifyTree.reader (d.policy r) (d.check r.1 u input)

def layout : d.model.Layout StdTree.A :=
  StdTree.forestPrefix d.iv d.model.driver rfl rfl

include d in
theorem size [Fintype F] : Fintype.card F = p :=
  (Fintype.card_congr d.digits).trans (Fintype.card_fin _)
include d in
theorem extensionSize [Fintype F] [Fintype E] : Fintype.card E = p^6 := by
  rw [Fintype.card_congr d.coords.toEquiv,Fintype.card_fun,d.size,Fintype.card_fin]

theorem paidPrefix (m : Msg F 128 16384) (a : Hash) :
    (d.model.prefixKeys m a).length = 83886226 := by
  rw [d.model.prefixSize]
  change (StdTree.setup d.iv).length + 128 * (5 * 131072 + 1) = _
  unfold StdTree.setup
  rw [List.length_map,List.length_finRange]

end Standard
end
end R6.R3