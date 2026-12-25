import Square
import Admit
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
variable {A r s : ℕ} {δ ε e : ℚ}

/-- Binding of the two accepted claims in the same public world. -/
def bindingSecure (r : ℕ) (ε : ℚ) :=
  ∀ i (J : Finset (Fin n)), J.card = r → d.bindingRisk i J ≤ ε

theorem binding [NeZero K] (layout : d.Layout A)
    (card : Fintype.card F = p) (ext : Fintype.card E = p^6) (hc : d.complete δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (gap : r+2=k)
    (he : 0 ≤ e) (sq : ε + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 ≤ e^2)
    (security : d.bindingSecure r ε) :
    (1-δ-delta K n p) - e / rho n r s ≤ R6.cost K L V p (4*K*s) := by
  refine main_count d.honest (d.admissible layout card hc (by omega)) hr hs (by omega) ?_
  intro i J hj
  refine root_bound (d.square i J card (hj.symm ▸ gap) ext) he ?_
  exact le_trans (add_le_add (add_le_add (security i J hj) le_rfl) le_rfl) sq

abbrev Standard128 (R C E F : Type) [Field E] [Field F] (p L : ℕ) :=
  Protocol R C E F p 128 131072 16384 (2^40) L
variable {bytes : ℕ}
theorem binding128 {d : Standard128 R C E F p L} (layout : d.Layout A)
    (hp : p = 2013265921 ∨ p = 2130706433)
    (card : Fintype.card F = p) (ext : Fintype.card E = p^6) (hc : d.complete (1/100))
    (security : d.bindingSecure 16382 eB) :
    (1-1/100-delta 128 131072 p) - eCap / rho 131072 16382 14 ≤
      R6.cost 128 L (2^40) p 7168 :=
  d.binding (s := 14) layout card ext hc (by decide) (by decide) (by decide)
    (by unfold eCap; decide +kernel) (capB hp) security

theorem babyBinding {d : Standard128 R C E F 2013265921 L} (layout : d.Layout A)
    (card : Fintype.card F = 2013265921) (ext : Fintype.card E = 2013265921^6)
    (hc : d.complete (1/100)) (security : d.bindingSecure 16382 eB)
    (capacity : L ≤ 8*bytes) : 398129 ≤ bytes :=
  byteBound (babyB (L := L) (binding128 layout (Or.inl rfl) card ext hc security)
    (massB (Or.inl rfl))) capacity

theorem koalaBinding {d : Standard128 R C E F 2130706433 L} (layout : d.Layout A)
    (card : Fintype.card F = 2130706433) (ext : Fintype.card E = 2130706433^6)
    (hc : d.complete (1/100)) (security : d.bindingSecure 16382 eB)
    (capacity : L ≤ 8*bytes) : 399302 ≤ bytes :=
  byteBound (koalaB (L := L) (binding128 layout (Or.inr rfl) card ext hc security)
    (massB (Or.inr rfl))) capacity

end
end R6.R3.Protocol