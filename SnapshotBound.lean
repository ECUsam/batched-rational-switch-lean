import ByKeyReplay
import BindingBound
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
variable {A r s T : ℕ} {δ ε : ℚ}
def snapshotSecure (r T : ℕ) (ε : ℚ) :=
  ∀ i (J : Finset (Fin n)), J.card = r → d.keyRisk i J T ≤ ε

theorem snapshot [NeZero K] (layout : d.Layout A) (card : Fintype.card F = p)
    (hc : d.complete δ) (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k) (ht : r < T)
    (security : d.snapshotSecure r T ε) :
    (1-δ-delta K n p) - ε / rho n r s ≤ R6.cost K L V p (4*K*s) := by
  refine main_count d.honest (d.admissible layout card hc (by omega)) hr hs hk ?_
  intro i J hj
  exact (d.singleKey i J (hj.symm ▸ ht : J.card < T)).trans (security i J hj)

variable {bytes : ℕ}
theorem snapshot128 {d : Standard128 R C E F p L} (layout : d.Layout A)
    (card : Fintype.card F = p) (hc : d.complete (1/100))
    (security : d.snapshotSecure 42199 42200 eS) :
    (1-1/100-delta 128 131072 p) - eS / rho 131072 42199 54 ≤
      R6.cost 128 L (2^40) p 27648 :=
  d.snapshot (s := 54) layout card hc (by decide) (by decide) (by decide)
    (by decide) security

theorem babySnapshot {d : Standard128 R C E F 2013265921 L} (layout : d.Layout A)
    (card : Fintype.card F = 2013265921) (hc : d.complete (1/100))
    (security : d.snapshotSecure 42199 42200 eS)
    (capacity : L ≤ 8*bytes) : 1579580 ≤ bytes :=
  byteBound (babyS (L := L) (snapshot128 layout card hc security)
    (massS (Or.inl rfl))) capacity

theorem koalaSnapshot {d : Standard128 R C E F 2130706433 L} (layout : d.Layout A)
    (card : Fintype.card F = 2130706433) (hc : d.complete (1/100))
    (security : d.snapshotSecure 42199 42200 eS)
    (capacity : L ≤ 8*bytes) : 1584103 ≤ bytes :=
  byteBound (koalaS (L := L) (snapshot128 layout card hc security)
    (massS (Or.inr rfl))) capacity

end
end R6.R3.Protocol