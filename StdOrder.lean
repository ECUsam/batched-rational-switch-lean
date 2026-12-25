import StdSlices

/-! The forward machine reads the exact paid list in order, not just
a permutation or a set of its keys. This is a pointwise equality before
conditioning on any of the prefix events. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

variable {R E F : Type} [Field F] {k : ℕ} (iv : Word) (d : Shape F 131072)
    (z : (R × Pt E) × Msg F 128 k) (a : Hash)
    (hs : d.setup = init iv (start 0)) (hm : d.mask = masks)

local notation "seqK" => (fun i => Machine.key (machine (R:=R) (E:=E) (k:=k) iv d) i z a)

def base (r : ℕ) : ℕ := 18 + r * 655361
def beginLevel (r h : ℕ) : ℕ := base r + (655360 - width h)

theorem startSlice : Slice seqK 0 18 (setup iv) := by
  exact Slice.mappedFin (s:=0) (n:=18) (fun h => init iv (start h))
    (fun h => ⟨start h,(Nat.zero_add _).symm,initKey iv d z a h⟩)

include hs hm

theorem leafSlice (r : Root) (j : Col) :
    Slice seqK (base r.val + 4*j.val) (base r.val + 4*(j.val+1))
      (Merkle.leaf d z.2 a r j) := by
  have band (b : Fin 4) :
      Slice seqK (base r.val + 4*j.val + b.val) (base r.val + 4*j.val + b.val + 1)
        [d.addr z.2 a b (r,j)] :=
    Slice.one (slot (.read b r j)) _ (by
      rw [slot_eq]
      simp only [base,Call.root,Call.off,Nat.add_assoc]) (leafKey iv d z a hs hm r j b)
  have h := (((band 0).append (band 1)).append (band 2)).append (band 3)
  rw [show base r.val + 4*(j.val+1) = base r.val + 4*j.val + (3:Fin 4).val + 1 by omega]
  exact h

theorem levelSlice (r : Root) (h : ℕ) (hh : h < 17) :
    Slice seqK (beginLevel r.val h) (beginLevel r.val (h+1))
      ((List.range (2^(17-(h+1)))).map (Merkle.node d z.2 a (cfg iv a) r (h+1))) := by
  have shift : beginLevel r.val (h+1) = beginLevel r.val h + width (h+1) := by
    unfold beginLevel
    have := bounds h
    have := half hh
    omega
  rw [shift]
  apply Slice.mapped
  intro j hj
  refine ⟨slot (.node r h hh j hj),?_,nodeKey iv d z a hs hm r (h+1) hh j hj⟩
  rw [slot_eq]
  simp only [Call.root,Call.off,beginLevel,base,Nat.add_assoc]

theorem rootSlice (r : Root) :
    Slice seqK (base r.val) (base (r.val+1)) (Merkle.keys d z.2 a (cfg iv a) r 17) := by
  have leaves := Slice.overFin (Merkle.leaf d z.2 a r) (fun j => base r.val + 4*j)
    (leafSlice iv d z a hs hm r)
  have inner : Slice seqK (beginLevel r.val 0) (beginLevel r.val 17)
      (Merkle.interior d z.2 a (cfg iv a) r 17) :=
    Slice.overRange _ (beginLevel r.val) (levelSlice iv d z a hs hm r)
  have first := Slice.one (s:=beginLevel r.val 17) (k:=seqK) (slot (.first r))
    _ (by rw [slot_eq]; rfl) (wrapKey iv d z a hs hm r)
  have last := Slice.one (s:=beginLevel r.val 17+1) (k:=seqK) (slot (.last r)) _
    (by
      rw [slot_eq]
      change base r.val + 655360 = base r.val + 655359 + 1
      omega) (lastKey iv d z a hs hm r)
  have lastEq : base (r.val + 1) = beginLevel r.val 17 + 1 + 1 := by
    unfold beginLevel base
    rw [show width 17 = 1 by decide]
    omega
  rw [lastEq]
  exact (leaves.append inner).append (first.append last)

theorem ordered :
    setup iv ++ Merkle.forest d z.2 a (cfg iv a) 17 =
      List.ofFn (fun i : Fin cap => (machine (R:=R) (E:=E) (k:=k) iv d).key
        ⟨i.val,Nat.lt_trans i.isLt (by decide +kernel : cap < N)⟩ z a) := by
  have forest := Slice.overFin (fun r => Merkle.keys d z.2 a (cfg iv a) r 17) base
    (rootSlice iv d z a hs hm)
  exact ((startSlice iv d z a).append forest).trace

end
end R6.R3.StdTree