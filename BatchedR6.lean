import Bounds
import SnapshotPath
import AnchorSample

/-!
# R6: communication lower bounds for four-band commitments

The final byte theorems use the finite model of Batch. Each is a
standalone implication, with no premises about any intermediate masses,
cardinalities of decoding lists or conditional independence estimates.
The public inputs are given. L is the number of additional proof bits.
-/
namespace R6.Batch
open Finset
open scoped Classical BigOperators
noncomputable section
variable {T F : Type} [Field F] [Fintype F] [Fintype T] [Nonempty T]
variable {K n k V p L r s threshold bytes : ℕ} {δ ε e : ℚ}

abbrev SnapshotGames (d : Batch T F p K n k V L) (ε : ℚ) (r threshold : ℕ) :=
  ∀ i (J : Finset (Fin n)), J.card = r →
    PathSnapshot (d.run.contained i J) ε J threshold

abbrev BindingGames (d : Batch T F p K n k V L) (ε : ℚ) (r : ℕ) :=
  ∀ i (J : Finset (Fin n)), J.card = r →
    AnchorGame (d.run.contained i J) ε p k d.points J

variable {d : Batch T F p K n k V L}

def snapshotTests (games : SnapshotGames d ε r threshold) :
    ∀ i (J : Finset (Fin n)), J.card = r →
      CoupledSnapshot (d.run.contained i J) ε r threshold :=
  fun i J hj => hj ▸ (games i J hj).toGame

def bindingTests (h : HonestPrefix d δ) (gap : r+2=k) (games : BindingGames d ε r) :
    ∀ i (J : Finset (Fin n)), J.card = r →
      CoupledBinding (d.run.contained i J) ε p :=
  fun i J hj => AnchorGame.toGame d.points J (games i J hj) h.card (by omega)

/-- Snapshot theorem, exact rational (log-free) form. -/
theorem snapshotLower [NeZero K] (h : HonestPrefix d δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k) (ht : r < threshold)
    (games : SnapshotGames d ε r threshold) :
    (1-δ-delta K n p) - ε / rho n r s ≤ cost K L V p (4*K*s) :=
  firstSnapshot (h.conditions (by omega)) hr hs hk ht (snapshotTests games)

/-- Binding theorem, using only the independent two-arm experiment.
The rational e can be any upper approximation to the square root. -/
theorem bindingLower [NeZero K] (h : HonestPrefix d δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (gap : r+2=k)
    (he : 0 ≤ e) (sq : ε + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 ≤ e^2)
    (games : BindingGames d ε r) :
    (1-δ-delta K n p) - e / rho n r s ≤ cost K L V p (4*K*s) :=
  twoBindings (h.conditions (by omega)) hr hs gap he sq (bindingTests h gap games)

theorem babySnapshot {d : Fixed T F 2013265921 L}
    (h : HonestPrefix d (1/100)) (games : SnapshotGames d eS 42199 42200)
    (capacity : L ≤ 8*bytes) : 1579580 ≤ bytes :=
  byteBound (babySnapshotBits h (snapshotTests games)) capacity

theorem babyBinding {d : Fixed T F 2013265921 L}
    (h : HonestPrefix d (1/100)) (games : BindingGames d eB 16382)
    (capacity : L ≤ 8*bytes) : 398129 ≤ bytes :=
  byteBound (babyBindingBits h (bindingTests h (by decide) games)) capacity

theorem koalaSnapshot {d : Fixed T F 2130706433 L}
    (h : HonestPrefix d (1/100)) (games : SnapshotGames d eS 42199 42200)
    (capacity : L ≤ 8*bytes) : 1584103 ≤ bytes :=
  byteBound (koalaSnapshotBits h (snapshotTests games)) capacity

theorem koalaBinding {d : Fixed T F 2130706433 L}
    (h : HonestPrefix d (1/100)) (games : BindingGames d eB 16382)
    (capacity : L ≤ 8*bytes) : 399302 ≤ bytes :=
  byteBound (koalaBindingBits h (bindingTests h (by decide) games)) capacity

end
end R6.Batch
