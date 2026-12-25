import ByKey
import MaskReplay
import Events

/-! From the raw-coordinate coupling to one paid, accepting verifier run
with an undersized first snapshot. The left-hand side uses the honest
sample space. The right-hand side uses a public table and an independent
private table, with the same public input, point and prover coins. -/

set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1500000
namespace R6.R3.Protocol
open Finset FrozenLog ReaderTree
open scoped Classical BigOperators
noncomputable section
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L) (i : Block K) (J : Finset (Fin n))

def keyTrial (z : PairTape R C E F K k) : Prop :=
  let w := d.mixed i J z
  d.keyClean w ∧ accepts w.1.2 (d.driver.prog w) ∧
    avoids w.1.2 (d.omitted i J z) (d.driver.prog w)

def keyFailure (T : ℕ) (z : PairTape R C E F K k) : Prop :=
  let w := d.mixed i J z
  let run := d.replaySim z.1.1.1 z.1.1.2 (d.omitted i J z) z.1.2 z.2
  avoids w.1.2 (d.omitted i J z) (d.driver.prog w) ∧ d.snapshotFailure T z.1.2 w run.2

theorem keyTrial_failure (T : ℕ) (small : J.card < T)
    (z : PairTape R C E F K k) (pass : d.keyTrial i J z) : d.keyFailure i J T z := by
  let w := d.mixed i J z
  let del := d.omitted i J z
  let r := d.dig w.2 w.1.2 i.2
  have yes : d.honest.accept w := ⟨pass.2.1,pass.1.2⟩
  have off : ∀ q, ¬del q → w.1.2 q = z.1.2 q := by
    intro q hq
    exact ite_eq_right hq
  have hv := sameVisits off _ pass.2.2
  have ok := (ReaderTree.replay off _ pass.2.2).mp pass.2.1
  have eq : d.replaySim z.1.1.1 z.1.1.2 del z.1.2 z.2 =
      ((d.built w).1,d.simulated w del z.1.2) :=
    d.simReplay w del z.1.2 z.2 rfl
  refine And.intro pass.2.2 ?_
  unfold snapshotFailure
  rw [eq]
  refine ⟨d.simCost w del z.1.2 hv yes,ok,i.2,d.simReg w del z.1.2 i.2,?_⟩
  apply lt_of_le_of_lt _ small
  apply card_le_card
  have de : del = removed J (fun j => d.shape.addr w.2 w.1.2 i.1 (i.2,j)) :=
    d.omitted_eq i J z pass.1
  let ks := d.prefixKeys w.2 w.1.2
  have incl : ∀ q ∈ Merkle.keys d.shape w.2 w.1.2 (d.cfg w.1.2) i.2 d.height,
      q ∈ ks := fun q hq => List.mem_append.mpr (.inr
        (Merkle.forest_contains _ _ _ _ _ _ q hq))
  have single : ∀ q l, q ∈ ks → l ∈ ks → w.1.2 q = w.1.2 l → q = l :=
    fun q l hq hl => pass.1.1.1.1.1 q hq l hl
  change snapRead (d.pol w.1.1.1.1) (d.simulated w del z.1.2) r z.1.2 r
    (Merkle.route d.height) ⊆ J
  rw [simulated]
  generalize tailDef : prune del (d.built w).2 ++ prep (visits z.1.2 (d.driver.prog w)) = tail
  rw [de]
  exact snapRead_subset d.shape w.2 w.1.2 (d.cfg w.1.2) i.2 d.height d.exactHeight ks incl
    (d.pol w.1.1.1.1) (d.regs w.2 w.1.2) r (d.member _ _ _) tail i.1 J z.1.2 single
    (fun q hq => (off q (by rw [de]; exact hq)).symm)

variable [Fintype R] [Fintype C] [Fintype E] [Fintype F]

theorem exactKeyMass :
    hitMass d.honest.good d.honest.access i J = 𝔼 z, armFlag (d.keyTrial i J z) := by
  have h := (d.byKey i J).marginal
  refine Eq.trans ?_ h
  unfold hitMass
  apply expect_congr rfl
  intro w _
  by_cases test : d.honest.contained i J w
  · rw [ite_eq_left test]
    exact ite_eq_left test
  · rw [ite_eq_right test]
    exact ite_eq_right test

theorem paidKeyMass (T : ℕ) (small : J.card < T) :
    hitMass d.honest.good d.honest.access i J ≤ 𝔼 z, armFlag (d.keyFailure i J T z) := by
  rw [d.exactKeyMass i J]
  exact expect_le_expect (fun z _ => monotone (d.keyTrial_failure i J T small z))

def keyRisk (threshold : ℕ) := 𝔼 z, armFlag (d.keyFailure i J threshold z)

theorem singleKey {threshold : ℕ} (ht : J.card < threshold) :
    hitMass d.honest.good d.honest.access i J ≤ d.keyRisk i J threshold :=
  d.paidKeyMass i J threshold ht

end
end R6.R3.Protocol
