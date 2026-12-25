import BandLayout
import Site

/-!
# Agreement of all final leaf digests

A changed band can affect an intermediate key outside J. On that key the
same label-indexed spare word is used on both sides. Every other leaf
transition uses the public table, by injectivity on the respective run.
-/
namespace R6.R3.Shape
open Finset FrozenLog
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {n K k : ℕ}
variable (d : Shape F n)

def leaves (m : Msg F K k) (a : Hash) : Coord K n → Word :=
  fun c => a (d.addr m a 3 c)

def idealAt (m : Msg F K k) (i : Block K) (J : Finset (Fin n)) (a : Hash)
    (h : Spare n Word) := patched J ((d.schedule m i).site a) a h

theorem setup_fixed (m : Msg F K k) (i : Block K) (J : Finset (Fin n))
    (a : Hash) (h : Spare n Word) (r : (d.schedule m i).ready J a) :
    d.idealAt m i J a h d.setup = a d.setup := by
  apply keep
  rintro ⟨j,hj,e⟩
  exact r.2 j hj (Or.inl e)

theorem next_fixed (m : Msg F K k) (i : Block K) (J : Finset (Fin n))
    (a : Hash) (h : Spare n Word) (r : (d.schedule m i).ready J a)
    (dis : Function.Injective (fun l : Label K n =>
      d.addr m (d.idealAt m i J a h) l.1 l.2)) (b : Fin 4) (c : Coord K n) :
    d.idealAt m i J a h (d.addr m (d.idealAt m i J a h) b c) =
      if (b,c.1) = i ∧ c.2 ∉ J then h c.2 else a (d.addr m (d.idealAt m i J a h) b c) := by
  have same (j : Fin n) : d.addr m (d.idealAt m i J a h) i.1 (i.2,j) =
      (d.schedule m i).site a j :=
    congrFun (Schedule.unchanged J a h _ r).1 j
  split
  · next ok =>
    rcases c with ⟨l,j⟩
    change (b,l) = i ∧ j ∉ J at ok
    obtain ⟨rfl,hj⟩ := ok
    have he := same j
    rw [show d.addr m (d.idealAt m (b,l) J a h) b (l,j) =
      (d.schedule m (b,l)).site a j from he]
    exact takeAt J _ a h r.1 j hj
  · next no =>
    apply keep
    rintro ⟨j,hj,eq⟩
    have sameLabel : (i.1,i.2,j) = (b,c) := dis ((same j).trans eq)
    have he := congrArg (fun z : Label K n => (z.1,z.2.1)) sameLabel
    have hj' : j = c.2 := congrArg (fun z : Label K n => z.2.2) sameLabel
    exact no ⟨he.symm,hj' ▸ hj⟩

variable (i : Block K) (J : Finset (Fin n)) (z : Rest F K k i)
  (a : Hash) (h : Spare n Word) (x y : OneBand F k)

local notation "mx" => Equiv.symm (splitBand F k i) (z,x)
local notation "my" => Equiv.symm (splitBand F k i) (z,y)
local notation "ax" => d.idealAt mx i J a h
local notation "ay" => d.idealAt my i J a h

theorem value_fixed (pr : projection d.α J x = projection d.α J y)
    (b : Fin 4) (c : Coord K n) (ok : ¬((b,c.1) = i ∧ c.2 ∉ J)) :
    payload (code K k d.α d.inj) mx b c =
      payload (code K k d.α d.inj) my b c := by
  have ex := payload_band d.α d.inj mx (b,c.1) c.2
  have ey := payload_band d.α d.inj my (b,c.1) c.2
  refine ex.trans (Eq.trans ?_ ey.symm)
  by_cases hb : (b,c.1) = i
  · have hj : c.2 ∈ J := Classical.byContradiction fun hn => ok ⟨hb,hn⟩
    rw [hb, split_here, split_here]
    exact congrFun pr ⟨c.2,hj⟩
  · rw [split_other i z x _ hb, split_other i z y _ hb]

theorem sameLeaves (pr : projection d.α J x = projection d.α J y)
    (rx : (d.schedule mx i).ready J a) (ry : (d.schedule my i).ready J a)
    (dx : Function.Injective (fun l : Label K n => d.addr mx ax l.1 l.2))
    (dy : Function.Injective (fun l : Label K n => d.addr my ay l.1 l.2)) :
    d.leaves mx ax = d.leaves my ay := by
  funext c
  let eq (b : Fin 4) := ax (d.addr mx ax b c) = ay (d.addr my ay b c)
  have step (b : Fin 4) (same : (d.addr mx ax b c).1 = (d.addr my ay b c).1) : eq b := by
    unfold eq
    rw [d.next_fixed mx i J a h rx dx b c, d.next_fixed my i J a h ry dy b c]
    split
    · rfl
    · next no =>
      apply congrArg a
      exact Prod.ext same (congrArg d.pack (d.value_fixed i J z x y pr b c no))
  have e0 : eq 0 := by
    apply step
    simp only [addr, incoming, enter0, table, d.setup_fixed mx i J a h rx,
      d.setup_fixed my i J a h ry]
  have e1 : eq 1 := step _ e0
  have e2 : eq 2 := step _ e1
  exact step 3 e2

end
end R6.R3.Shape
