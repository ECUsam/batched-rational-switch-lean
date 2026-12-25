import Executable
/-! Standard, homogeneous, unsigned first batch. Two independent implications.
No layout, freshness, coverage, fiber, or simulation certificate is an input. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 1200000
namespace R6.R3.Standard
open Finset
open scoped Classical BigOperators
noncomputable section
variable {S E F : Type} [Field E] [Field F] [Fintype E] [Fintype F] [Fintype S] [Nonempty S]
  {p L bytes : ℕ} (d : Standard S E F p L)

/-- Acceptance refers to one run of the actual checker with one ordered
transcript of setup, roots, anchors, proving and verification. -/
def completes : Prop :=
  1-1/100 ≤ 𝔼 w : Trial S E F,
    if (d.verifier w).result (d.policy w.1.1.1.1) w.1.2 = true ∧
      cost (d.policy w.1.1.1.1) (d.transcript w) ≤ 2^40 then (1:ℚ) else 0

def snapshotSecurity : Prop :=
  ∀ i (J : Finset (Fin 131072)), J.card = 42199 →
    d.model.chargedRisk i J 42200 ≤ eS

def bindingSecurity : Prop :=
  ∀ i (J : Finset (Fin 131072)), J.card = 16382 →
    d.model.bindingRisk i J ≤ eB

omit [Nonempty S] in
theorem complete (hc : d.completes) : d.model.complete (1/100) := by
  refine le_trans hc (le_of_eq ?_)
  apply expect_congr rfl
  intro w _
  simp only [d.accepts_iff]

def prefixCertificate (hc : d.completes) :
    Batch.HonestPrefix d.model.driver.batch (1/100) :=
  d.model.honestPrefix d.layout d.size (d.complete hc)

omit [Nonempty S] in
theorem snapshotGame (h : d.snapshotSecurity) : d.model.snapshotSecure 42199 42200 eS := by
  intro i J hj
  rw [← d.model.chargedRisk_eq]
  exact h i J hj

theorem snapshotInequality (hc : d.completes) (h : d.snapshotSecurity) :
    (1-1/100-delta 128 131072 p) - eS / rho 131072 42199 54 ≤
        R6.cost 128 L (2^40) p 27648 :=
  Protocol.snapshot128 d.layout d.size (d.complete hc) (d.snapshotGame h)

theorem bindingInequality (hp : p = 2013265921 ∨ p = 2130706433)
    (hc : d.completes) (h : d.bindingSecurity) :
    (1-1/100-delta 128 131072 p) - eCap / rho 131072 16382 14 ≤
        R6.cost 128 L (2^40) p 7168 :=
  Protocol.binding128 d.layout hp d.size d.extensionSize (d.complete hc) h

theorem babySnapshot (d : Standard S E F 2013265921 L)
    (hc : d.completes) (h : d.snapshotSecurity) (capacity : L ≤ 8*bytes) :
    1579580 ≤ bytes :=
  byteBound (babyS (L := L) (d.snapshotInequality hc h) (massS (Or.inl rfl))) capacity

theorem babyBinding (d : Standard S E F 2013265921 L)
    (hc : d.completes) (h : d.bindingSecurity) (capacity : L ≤ 8*bytes) :
    398129 ≤ bytes :=
  byteBound (babyB (L := L) (d.bindingInequality (Or.inl rfl) hc h)
    (massB (Or.inl rfl))) capacity

theorem koalaSnapshot (d : Standard S E F 2130706433 L)
    (hc : d.completes) (h : d.snapshotSecurity) (capacity : L ≤ 8*bytes) :
    1584103 ≤ bytes :=
  byteBound (koalaS (L := L) (d.snapshotInequality hc h) (massS (Or.inr rfl))) capacity

theorem koalaBinding (d : Standard S E F 2130706433 L)
    (hc : d.completes) (h : d.bindingSecurity) (capacity : L ≤ 8*bytes) :
    399302 ≤ bytes :=
  byteBound (koalaB (L := L) (d.bindingInequality (Or.inr rfl) hc h)
    (massB (Or.inr rfl))) capacity
end
end R6.R3.Standard