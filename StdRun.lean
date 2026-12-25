import StdProgram

/-! Forward evaluation of every R3 tree key. No good-event hypotheses
are needed for the correspondence of traces. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

def params (iv : Word) (read : ↥(setup iv).toFinset → Word) : Merkle.Params where
  iv := iv
  address := wrapAddr
  nodeState h j :=
    let t := Fin.ofNat 18 h
    mask (Fin.ofNat 131072 j) (read ⟨init iv (start t),List.mem_toFinset.mpr (early iv t)⟩)

def cfg (iv : Word) (a : Hash) := params iv (fun q => a q.val)
def masks (v : Word) (j : Col) := mask j v

variable {R E F : Type} [Field F] {k : ℕ} (iv : Word) (d : Shape F 131072)
  (z : (R × Pt E) × Msg F 128 k) (a : Hash)

local notation "m" => machine (R:=R) (E:=E) (k:=k) iv d

theorem initKey (h : Fin 18) : (m).key (start h) z a = init iv (start h) := by
  have hi : (m).g.active (start h) := Nat.lt_trans h.isLt (by decide +kernel : 18 < cap)
  change (m).key (start h) (z,a).1 (z,a).2 = _
  rw [(m).render _ hi (z,a), Machine.eval,show (m).op (start h) = .setup from start_eq h]
  rfl

theorem readKey (u : Call) : (m).key (slot u) z a =
    ((layers iv).atState ((m).values (z,a)) ((action u).addr cell),
      (action u).body (blocks d.pack) ((m).piece z) ((m).values (z,a)) (slot u)) := by
  change (m).key (slot u) (z,a).1 (z,a).2 = _
  rw [(m).render _ (live u).2 (z,a), Machine.eval,show (m).op (slot u) = action u from call_eq u]
  rfl

theorem startKey (h : Fin 18) (j : Col) :
    (layers iv).atState ((m).values (z,a)) (.layer (cellLoc h j)) =
      mask j (a (init iv (start h))) := by
  change mask (column (cellLoc h j)) (a ((m).key (start (height (cellLoc h j))) z a)) = _
  rw [height_loc,column_loc,initKey]

theorem nextKey (r : Root) (j : Col) (b : Fin 4) (hb : b ≠ 0) :
    (m).key (slot (.read b r j)) z a =
      (a ((m).key (slot (.read (b-1) r j)) z a),d.pack ((m).piece z (b,r,j))) := by
  rw [readKey,action,ite_eq_right hb]
  rfl

variable (hs : d.setup = init iv (start 0)) (hm : d.mask = masks)
include hs hm in
theorem leafKey (r : Root) (j : Col) (b : Fin 4) :
    (m).key (slot (.read b r j)) z a = d.addr z.2 a b (r,j) := by
  have e₀ : (m).key (slot (.read 0 r j)) z a = d.addr z.2 a 0 (r,j) := by
    rw [readKey,action,ite_eq_left rfl]
    change ((layers iv).atState ((m).values (z,a)) (.layer (cellLoc 0 j)),d.pack ((m).piece z (0,r,j))) =
      (d.mask (a d.setup) j,d.pack ((m).piece z (0,r,j)))
    rw [startKey,hs,hm]
    rfl
  have e₁ : (m).key (slot (.read 1 r j)) z a = d.addr z.2 a 1 (r,j) := by
    rw [nextKey _ _ _ _ _ _ _ (by decide),show (1 : Fin 4)-1 = 0 by decide,e₀]
    rfl
  have e₂ : (m).key (slot (.read 2 r j)) z a = d.addr z.2 a 2 (r,j) := by
    rw [nextKey _ _ _ _ _ _ _ (by decide),show (2 : Fin 4)-1 = 1 by decide,e₁]
    rfl
  fin_cases b
  · exact e₀
  · exact e₁
  · exact e₂
  · change (m).key (slot (.read 3 r j)) z a = _
    rw [nextKey _ _ _ _ _ _ _ (by decide),show (3 : Fin 4)-1 = 2 by decide,e₂]
    rfl

include hs hm in
theorem nodeKey (r : Root) (h : ℕ) (hh : h ≤ 17) (j : ℕ) (hj : j < width h) :
    (m).key (slot (atNode r h hh j hj)) z a = Merkle.node d z.2 a (cfg iv a) r h j := by
  induction h generalizing j with
  | zero =>
    rw [atNode,Merkle.node,leafKey iv d z a hs hm]
    have e : Fin.ofNat 131072 j = ⟨j,hj⟩ := Fin.ext (Nat.mod_eq_of_lt hj)
    rw [e]
  | succ h ih =>
    rw [atNode,readKey,action,Merkle.node]
    let l := atNode r h (by omega) (2*j) (leftBound hh hj)
    let t := atNode r h (by omega) (2*j+1) (rightBound hh hj)
    change ((layers iv).atState ((m).values (z,a))
      (.layer (cellLoc (layer h hh) (nodeCol _ _ hj))),Merkle.pair
      (a ((m).key (slot l) z a),a ((m).key (slot t) z a))) = _
    dsimp only [l,t]
    rw [startKey,ih _ _ (leftBound hh hj),ih _ _ (rightBound hh hj)]
    have hl : Fin.ofNat 18 (h+1) = layer h hh := Fin.ext (Nat.mod_eq_of_lt (by omega))
    have hc : Fin.ofNat 131072 j = nodeCol _ _ hj := Fin.ext (Nat.mod_eq_of_lt
      (lt_of_lt_of_le hj (bounds _).2))
    simp only [cfg,params,hl,hc]

include hs hm in
theorem wrapKey (r : Root) :
    (m).key (slot (.first r)) z a = Merkle.first d z.2 a (cfg iv a) r 17 := by
  rw [readKey,action]
  change (iv,wrapRaw (a ((m).key (slot (atNode r 17 le_rfl 0 _)) z a))) = _
  rw [nodeKey iv d z a hs hm]
  rfl

include hs hm in
theorem lastKey (r : Root) :
    (m).key (slot (.last r)) z a = Merkle.last d z.2 a (cfg iv a) r 17 := by
  rw [readKey,action]
  change (a ((m).key (slot (.first r)) z a), (496:Raw)) = _
  rw [wrapKey iv d z a hs hm]
  rfl

end
end R6.R3.StdTree