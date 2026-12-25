import StdForest

/-! No padding or implicit oracle calls on the live segment. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

theorem innerSlot (u : ℕ) (lt : u < 655359) (t : ℕ) (h : ℕ)
    (range : h + t = 17) (lo : 655360 - width h ≤ u) :
    ∃ v < 17, ∃ j < width (v+1), 655360 - width v + j = u := by
  induction t generalizing h with
  | zero =>
    have he : h = 17 := by omega
    rw [he,show width 17 = 1 by decide] at lo
    omega
  | succ t ih =>
    by_cases he : 655360 - width (h+1) ≤ u
    · exact ih (h+1) (by omega) he
    · have hh : h < 17 := by omega
      have hb := bounds h
      have ht := half hh
      exact ⟨h,hh,u - (655360 - width h),by omega,by omega⟩

theorem rootSlot (r : Root) (u : ℕ) (hu : u < 655361) :
    ∃ v : Call, v.root = r ∧ v.off = u := by
  by_cases hr : u < 524288
  · let j : Col := ⟨u/4,by omega⟩
    let b : Fin 4 := ⟨u%4,Nat.mod_lt _ (by decide)⟩
    exact ⟨.read b r j,rfl, by simp only [Call.off,j,b]; omega⟩
  by_cases hi : u < 655359
  · have low : 655360 - width 0 ≤ u := by rw [show width 0 = 131072 by decide]; omega
    obtain ⟨h,hh,j,hj,eq⟩ := innerSlot u hi 17 0 rfl low
    exact ⟨.node r h hh j hj,rfl,eq⟩
  by_cases hl : u = 655359
  · exact ⟨.first r,rfl,hl.symm⟩
  · exact ⟨.last r,rfl,show 655360 = u by omega⟩

theorem covered (i : Loc) (hi : i.val < cap) :
    (∃ h, start h = i) ∨ ∃ v, slot v = i := by
  by_cases hs : i.val < 18
  · exact Or.inl ⟨⟨i.val,hs⟩,rfl⟩
  let r : Root := ⟨(i.val-18)/655361,by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    unfold cap at hi; omega⟩
  obtain ⟨v,hr,hu⟩ := rootSlot r ((i.val-18)%655361) (Nat.mod_lt _ (by decide))
  refine Or.inr ⟨v,Fin.ext ?_⟩
  rw [slot_eq,hr,hu]
  change 18 + (i.val - 18) / 655361 * 655361 + (i.val - 18) % 655361 = _
  rw [Nat.add_assoc,Nat.add_comm _ (_ % _),Nat.mul_comm _ 655361,Nat.mod_add_div]
  omega

variable {R E F : Type} [Field F] {p k V L : ℕ}

/-- Bidirectional equality of read sets for every table, including tables
on which first-band repetitions or digest collisions do occur. -/
theorem exactPaid (iv : Word) (d : Driver R E F p 128 131072 k V L)
    (hs : d.shape.setup = init iv (start 0)) (hm : d.shape.mask = masks)
    (z : (R × Pt E) × Msg F 128 k) (a : Hash) (q : Key) :
    q ∈ setup iv ++ Merkle.forest d.shape z.2 a (cfg iv a) 17 ↔
    ∃ i, i.val < cap ∧ (machine (R:=R) (E:=E) (k:=k) iv d.shape).key i z a = q := by
  constructor
  · exact (forestPrefix iv d hs hm).seen z a q
  rintro ⟨i,hi,rfl⟩
  rcases covered i hi with ⟨h,rfl⟩|⟨v,rfl⟩
  · rw [initKey]
    exact List.mem_append.mpr (.inl (early iv h))
  apply List.mem_append.mpr
  right
  apply Merkle.forest_contains d.shape z.2 a (cfg iv a) v.root
  cases v with
  | read b r j =>
    rw [leafKey iv d.shape z a hs hm]
    exact Merkle.mem_leaf d.shape z.2 a (cfg iv a) r 17 j b
  | node r h hh j hj =>
    rw [show slot (.node r h hh j hj) = slot (atNode r (h+1) hh j hj) by rfl,
        nodeKey iv d.shape z a hs hm, Merkle.keys_eq]
    exact List.mem_append.mpr (.inr (Merkle.node_in_upper d.shape z.2 a
      (cfg iv a) r 17 h hh j hj))
  | first r =>
    rw [wrapKey iv d.shape z a hs hm]
    exact List.mem_append.mpr (.inr (List.mem_cons_self ..))
  | last r =>
    rw [lastKey iv d.shape z a hs hm]
    exact List.mem_append.mpr (.inr (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

theorem leafDomain :
    (setupRaw (start 0)).val =
    0x435354330000000002000000000000010000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000f0 := by
  decide +kernel

theorem topDomain :
    (setupRaw (start 17)).val =
    0x435354330111000002000000000000010000000000000000000000000000800000000000000000000000000000000000000000000000000000000000000000f0 := by
  decide +kernel

theorem rootDomain :
    wrapAddr.val = 0x435354330312000002000000000000010000000000000000000000000000 := by
  decide +kernel

end
end R6.R3.StdTree