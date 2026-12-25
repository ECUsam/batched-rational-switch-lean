import Execution

/-!
# From equal retained columns to all registered roots

No replaced query occurs in the initialization log or above the four
leaf compressions. Hence the two executions share the public parameters
and agree on every upper-tree call that they actually make.
-/
namespace R6.R3.Protocol
open Finset FrozenLog
open scoped Classical
noncomputable section

variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
  (d : Protocol R C E F p K n k V L)

omit [NeZero n] in
theorem offLeaf (m : Msg F K k) (i : Block K) (J : Finset (Fin n))
    (a : Hash) (h : Spare n Word) (ready : (d.shape.schedule m i).ready J a)
    (q : Key) (fresh : ∀ b c, d.shape.addr m (d.shape.idealAt m i J a h) b c ≠ q) :
    d.shape.idealAt m i J a h q = a q := by
  apply keep
  rintro ⟨j,_,eq⟩
  exact fresh i.1 (i.2,j) ((congrFun (Schedule.unchanged J a h _ ready).1 j).trans eq)

variable (i : Block K) (J : Finset (Fin n)) (z : Rest F K k i)
  (a : Hash) (h : Spare n Word) (x y : OneBand F k)
local notation "mx" => Equiv.symm (splitBand F k i) (z,x)
local notation "my" => Equiv.symm (splitBand F k i) (z,y)
local notation "ax" => d.shape.idealAt mx i J a h
local notation "ay" => d.shape.idealAt my i J a h

theorem sharedCfg (rx : (d.shape.schedule mx i).ready J a)
    (hx : ForestRegular d.shape d.setup d.cfg d.height mx ax) : d.cfg ax = d.cfg a := by
  apply congrArg d.params
  funext q
  apply d.offLeaf mx i J a h rx q.val
  intro b c eq
  apply hx.2.1 b c
  rw [eq]
  exact List.mem_toFinset.mp q.property

theorem publicUpper (rx : (d.shape.schedule mx i).ready J a)
    (hx : ForestRegular d.shape d.setup d.cfg d.height mx ax) (r : Fin K) :
    ∀ q ∈ Merkle.upper d.shape mx ax (d.cfg a) r d.height, ax q = a q := by
  rw [← d.sharedCfg i J z a h x rx hx]
  intro q hq
  apply d.offLeaf mx i J a h rx q
  intro b c eq
  apply hx.2.2 b c r
  rwa [eq]

theorem equalDigests (pr : projection d.shape.α J x = projection d.shape.α J y)
    (rx : (d.shape.schedule mx i).ready J a) (ry : (d.shape.schedule my i).ready J a)
    (hx : ForestRegular d.shape d.setup d.cfg d.height mx ax)
    (hy : ForestRegular d.shape d.setup d.cfg d.height my ay)
    (dx : Function.Injective (fun l : Label K n => d.shape.addr mx ax l.1 l.2))
    (dy : Function.Injective (fun l : Label K n => d.shape.addr my ay l.1 l.2)) :
    d.dig mx ax = d.dig my ay := by
  funext r
  unfold dig
  rw [d.sharedCfg i J z a h x rx hx, d.sharedCfg i J z a h y ry hy]
  exact Merkle.root_eq d.shape mx my ax ay a (d.cfg a) r d.height d.exactHeight
    (congrFun (d.shape.sameLeaves i J z a h x y pr rx ry dx dy))
    (d.publicUpper i J z a h x rx hx r) (d.publicUpper i J z a h y ry hy r)

end
end R6.R3.Protocol
