import StdRun

/-! The Standard prefix instantiation. Only the fixed shape initialization
and mask convention are specified at the driver boundary. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

def leafSlot : Band ↪ Loc where
  toFun b := slot (.read b.1 b.2.1 b.2.2)
  inj' := by
    rintro ⟨b,r,j⟩ ⟨a,s,l⟩ h
    obtain ⟨e₁,e₂,e₃⟩ := Call.read.inj (slot.injective h)
    subst_vars; rfl

variable {R E F : Type} [Field F] {p k V L : ℕ} (iv : Word)
  (d : Driver R E F p 128 131072 k V L)
  (hs : d.shape.setup = init iv (start 0)) (hm : d.shape.mask = masks)

def forestPrefix (iv : Word) (d : Driver R E F p 128 131072 k V L)
    (hs : d.shape.setup = init iv (start 0)) (hm : d.shape.mask = masks) :
    ForestPrefix d (setup iv) (cfg iv) 17 A where
  small := by decide +kernel
  m := machine iv d.shape
  raw _ := rfl
  leaf := leafSlot
  live l := (live (.read l.1 l.2.1 l.2.2)).2
  first := by
    rintro ⟨r,j⟩
    change op (slot (.read 0 r j)) = _
    rw [call_eq,action,ite_eq_left rfl]
  later := by
    rintro b ⟨r,j⟩ hb
    change op (slot (.read b r j)) = _
    rw [call_eq,action,ite_eq_right hb]
    rfl
  data _ _ := rfl
  member z a l := leafKey iv d.shape z a hs hm l.2.1 l.2.2 l.1
  extra := by
    rintro z a q (hq|⟨r,hq⟩)
    · obtain ⟨h,_,rfl⟩ := List.mem_map.mp hq
      refine ⟨start h, Nat.lt_trans h.isLt (by decide +kernel : 18 < cap), ?_,
        initKey iv d.shape z a h⟩
      rintro ⟨b,r,j⟩ e
      have hi := (live (.read b r j)).1
      change slot (.read b r j) = start h at e
      rw [e] at hi
      exact (Nat.not_le.mpr h.isLt) hi
    · rcases List.mem_append.mp hq with hi|hi
      · obtain ⟨h,hh,hq⟩ := List.mem_flatMap.mp hi
        obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hq
        have u : h < 17 := List.mem_range.mp hh
        have v : j < width (h+1) := List.mem_range.mp hj
        refine ⟨slot (.node r h u j v),(live _).2,?_,
          nodeKey iv d.shape z a hs hm r (h+1) u j v⟩
        intro l e
        have he : Call.read l.1 l.2.1 l.2.2 = .node r h u j v := slot.injective e
        exact Call.noConfusion he
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
        rcases hi with rfl|rfl
        · refine ⟨slot (.first r),(live _).2,?_,wrapKey iv d.shape z a hs hm r⟩
          intro l e
          have he : Call.read l.1 l.2.1 l.2.2 = .first r := slot.injective e
          exact Call.noConfusion he
        · refine ⟨slot (.last r),(live _).2,?_,lastKey iv d.shape z a hs hm r⟩
          intro l e
          have he : Call.read l.1 l.2.1 l.2.2 = .last r := slot.injective e
          exact Call.noConfusion he

end
end R6.R3.StdTree