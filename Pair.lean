import Events
import Coins
import JointRoots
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

abbrev Shared (R F : Type) (n k : ℕ) {K : ℕ} (i : Block K) :=
  (R × Hash × Spare n Word) × Rest F K k i
variable (v : Shared R F n k i)

def source (x : OneBand F k) (u : Pt E) (c : C) : View R C E F K k :=
  ((((v.1.1,c),u),v.1.2.1),(splitBand F k i).symm (v.2,x))
def runArm (x : OneBand F k) (u : Pt E) (c : C) :=
  d.pass i J (source i v x u c) v.1.2.2
def eligible (x : OneBand F k) := ∃ u c, d.runArm i J v x u c
def roots (x : OneBand F k) :=
  let m := (splitBand F k i).symm (v.2,x)
  d.dig m (d.shape.idealAt m i J v.1.2.1 v.1.2.2)
def message (x : OneBand F k) := d.encode (rootRows i v.2 x i.2)

theorem sameRoots (x y : OneBand F k) (hx : d.eligible i J v x) (hy : d.eligible i J v y)
    (same : projection d.shape.α J x = projection d.shape.α J y) :
    d.roots i J v x = d.roots i J v y := by
  obtain ⟨u,c,hx⟩ := hx
  obtain ⟨t,b,hy⟩ := hy
  exact d.equalDigests i J v.2 v.1.2.1 v.1.2.2 x y same hx.1 hy.1
    hx.2.1.2.1.1 hy.2.1.2.1.1
    (d.shape.addr_inj _ hx.2.1.2.2) (d.shape.addr_inj _ hy.2.1.2.2)

/-- The binding game inspects neither the missing set nor the snapshot.
Only the accepted public inputs, point, registration and cost are tested. -/
def bindingFailure (a : Hash) (w y : View R C E F K k) (es : List Event) : Prop :=
  let pol := d.pol w.1.1.1.1
  (cost pol es ≤ 2*V ∧ ∀ j, d.dig w.2 w.1.2 j ∈ directory (log pol es)) ∧
  accepts a (d.driver.prog w) ∧ accepts a (d.driver.prog y) ∧
  w.1.1.1.1 = y.1.1.1.1 ∧ w.1.1.2 = y.1.1.2 ∧
  d.comm w.1.1.1.1 w.2 w.1.2 = d.comm y.1.1.1.1 y.2 y.1.2 ∧
  ∃ j, d.answer w.2 w.1.1.2 j ≠ d.answer y.2 y.1.1.2 j

def synced (w : View R C E F K k) (h : Spare n Word) : Prop :=
  let y := d.ideal i J w h
  avoids y.1.2 (d.erased i J y) (d.driver.prog y)

theorem synced_of_pass (w : View R C E F K k) (h : Spare n Word) (ok : d.pass i J w h) :
    d.synced i J w h :=
  (d.driver.avoidsMissing _ i J (d.budgetReads _ ok.2.1.1)).mp ok.2.2

def paired (x y : OneBand F k) (u : Pt E) (c b : C) :=
  let w := source i v x u c
  let z := source i v y u b
  let h := v.1.2.2
  (d.synced i J w h ∧ d.synced i J z h) ∧
  d.bindingFailure v.1.2.1 (d.ideal i J w h) (d.ideal i J z h)
    (d.events i J w h ++ d.events i J z h)

variable [Fintype F]
theorem pairWitness (x y : OneBand F k)
    (mem : y ∈ actualFiber d.shape.α J i (d.roots i J v) (d.anchor v.1.1) x)
    (u : Pt E) (c b : C)
    (ok : d.runArm i J v x u c ∧ d.runArm i J v y u b ∧
      Point.mle 20 (d.message i v x) u ≠ Point.mle 20 (d.message i v y) u) :
    d.paired i J v x y u c b := by
  let w := source i v x u c
  let z := source i v y u b
  let h := v.1.2.2
  have hx : d.pass i J w h := ok.1
  have hy : d.pass i J z h := ok.2.1
  have both := d.simPair (d.ideal i J w h) (d.ideal i J z h)
    (d.erased i J (d.ideal i J w h)) (d.erased i J (d.ideal i J z h)) v.1.2.1 rfl
    (d.singleBudget i J w h hx) (d.singleBudget i J z h hy)
  refine ⟨⟨d.synced_of_pass i J w h hx,d.synced_of_pass i J z h hy⟩,both,(d.replayed i J w h hx).1,(d.replayed i J z h hy).1,
    rfl,rfl,?_,i.2,ok.2.2⟩
  obtain ⟨eq,anchors⟩ := actualCommitments d.shape.α J i v.2 (d.roots i J v)
    (d.eligible i J v) (d.anchor v.1.1) (d.sameRoots i J v) x y
    ⟨u,c,hx⟩ ⟨u,b,hy⟩ mem
  exact funext fun j => Prod.ext (congrFun eq j) (anchors j)
end
end R6.R3.Protocol