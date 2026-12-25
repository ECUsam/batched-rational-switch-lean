import StdBytes

/-! The exact Standard schedule, including all inner levels. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

abbrev Action := Op N A 128 131072

def layer (h : ℕ) (hh : h < 17) : Fin 18 := ⟨h+1,by omega⟩
def nodeCol (h j : ℕ) (hj : j < width h) : Col :=
  ⟨j,lt_of_lt_of_le hj (bounds h).2⟩

theorem leftBound {h j : ℕ} (hh : h < 17) (hj : j < width (h+1)) :
    2*j < width h := by rw [half hh]; omega
theorem rightBound {h j : ℕ} (hh : h < 17) (hj : j < width (h+1)) :
    2*j+1 < width h := by rw [half hh]; omega

def action : Call → Action
  | .read b r j => if b = 0 then .first (r,j)
      else .next (slot (.read (b-1) r j)) (some (b,r,j))
  | .node r h hh j hj => .parent (cellLoc (layer h hh) (nodeCol _ _ hj))
      (slot (atNode r h hh.le (2*j) (leftBound hh hj)))
      (slot (atNode r h hh.le (2*j+1) (rightBound hh hj)))
  | .first r => .wrap (slot (atNode r 17 le_rfl 0 (by decide)))
  | .last r => .next (slot (.first r)) none

def op : Loc → Action := Function.extend slot action (fun _ => .setup)

theorem call_eq (u : Call) : op (slot u) = action u :=
  slot.injective.extend_apply _ _ _

theorem start_eq (h : Fin 18) : op (start h) = .setup := by
  apply Function.extend_apply'
  rintro ⟨u,e⟩
  have hu := (live u).1
  rw [e] at hu
  exact (Nat.not_le.mpr h.isLt) hu

theorem actValid (u : Call) : (action u).valid cell := by
  cases u with
  | read b r j => simp only [action]; split <;> trivial
  | node r h hh j hj =>
    intro l e
    have he := congrArg height e
    change height (cellLoc 0 l) = height (cellLoc (layer h hh) _) at he
    rw [height_loc,height_loc] at he
    have en : 0 = h+1 := congrArg Fin.val he
    omega
  | _ => trivial

theorem actEarlier (iv : Word) (u : Call) :
    (layers iv).earlier ((action u).addr cell) (· < slot u) := by
  have before (v : Call) (i : Fin A) : (layers iv).origin i < slot v :=
    Nat.lt_of_lt_of_le (show (start (height i)).val < 18 from (height i).isLt) (live v).1
  have linked (v : Call) (e : slot v < slot u) :
      (layers iv).earlier (.linked (slot v)) (· < slot u) :=
    ⟨e,fun i => ⟨before v i,before u i⟩⟩
  cases u with
  | read b r j =>
    simp only [action]
    split
    · exact before _ _
    · rename_i hb
      apply linked
      rw [Fin.lt_def,slot_eq,slot_eq]
      simp only [Call.root,Call.off]
      have lt : (b-1).val < b.val := by fin_cases b <;> simp_all
      omega
  | node => exact before _ _
  | first => trivial
  | last r =>
    apply linked
    rw [Fin.lt_def,slot_eq,slot_eq]
    simp only [Call.root,Call.off]
    omega

theorem actOrdered (u : Call) : (action u).ordered (· < slot u) := by
  cases u with
  | read b r j => simp only [action]; split <;> trivial
  | node r h hh j hj => exact ⟨nodeBefore r h hh j hj _ _,nodeBefore r h hh j hj _ _⟩
  | first r =>
    change slot (atNode r 17 le_rfl 0 _) < slot (.first r)
    rw [Fin.lt_def,slot_eq,slot_eq]
    simp only [atNode,Call.root,Call.off]
    have := nodeBounds (h:=16) (j:=0) (by decide) (by decide)
    omega
  | last => trivial

theorem actUnique (u v : Call)
    (e : (action u).tag (slot u) = (action v).tag (slot v)) : u = v := by
  rcases u with ⟨b,r,j⟩|⟨r,h,hh,j,hj⟩|⟨r⟩|⟨r⟩ <;>
    rcases v with ⟨a,s,t⟩|⟨s,l,hl,t,ht⟩|⟨s⟩|⟨s⟩ <;>
    simp only [action] at e <;> (try split_ifs at e) <;>
    simp only [Op.tag,Tag.first.injEq,Prod.mk.injEq,Tag.next.injEq,Tag.parent.injEq,
      Tag.wrap.injEq,slot.injective.eq_iff,reduceCtorEq] at e
  all_goals try simp only [Call.read.injEq,Call.first.injEq] at e
  all_goals try
    obtain ⟨e₁,e₂,e₃⟩ := atNode_inj _ _ _ _ _ _ _ _ _ _ e
    have e₄ : j = t := by omega
    subst_vars; rfl
  all_goals try exact congrArg Call.first (atNode_inj _ _ _ _ _ _ _ _ _ _ e).1
  all_goals try
    have ab : b = a := sub_left_injective e.1
    exact congrArg (fun q : Fin 4 × Root × Col => Call.read q.1 q.2.1 q.2.2)
      (show (b,r,j) = (a,s,t) from Prod.ext ab (Prod.ext e.2.1 e.2.2))
  all_goals grind

theorem noSetup (u : Call) (i : Loc) : (action u).tag (slot u) ≠ .setup i := by
  cases u <;> simp only [action] <;> (try split_ifs) <;> simp [Op.tag]

theorem runUnique (i j : Loc) (e : (op i).tag i = (op j).tag j) : i = j := by
  by_cases hi : ∃ u, slot u = i
  · obtain ⟨u,rfl⟩ := hi
    rw [call_eq] at e
    by_cases hj : ∃ v, slot v = j
    · obtain ⟨v,rfl⟩ := hj
      rw [call_eq] at e
      rw [actUnique _ _ e]
    · have : op j = .setup := Function.extend_apply' action _ _ hj
      rw [this] at e
      exact False.elim (noSetup u j e)
  · have h : op i = .setup := Function.extend_apply' action _ _ hi
    rw [h] at e
    by_cases hj : ∃ v, slot v = j
    · obtain ⟨v,rfl⟩ := hj
      rw [call_eq] at e
      exact False.elim (noSetup v i e.symm)
    · have : op j = .setup := Function.extend_apply' action _ _ hj
      rw [this] at e
      exact Tag.setup.inj e

def machine {R E F : Type} [Field F] {k : ℕ} (iv : Word) (d : Shape F 131072) :
    NativeMachine ((R × Pt E) × Msg F 128 k) Key Raw F 128 131072 A where
  g := layers iv
  blk := blocks d.pack
  cell := cell
  piece z l := payload (code 128 k d.α d.inj) z.2 l.1 l.2
  op := op
  valid := by
    intro i _
    by_cases hi : ∃ u, slot u = i
    · obtain ⟨u,rfl⟩ := hi
      rw [call_eq]
      exact actValid u
    · rw [show op i = .setup from Function.extend_apply' action _ _ hi]
      trivial
  addrOrder := by
    intro i _
    by_cases hi : ∃ u, slot u = i
    · obtain ⟨u,rfl⟩ := hi
      rw [call_eq]
      exact actEarlier iv u
    · rw [show op i = .setup from Function.extend_apply' action _ _ hi]
      trivial
  bodyOrder := by
    intro i _
    by_cases hi : ∃ u, slot u = i
    · obtain ⟨u,rfl⟩ := hi
      rw [call_eq]
      exact actOrdered u
    · rw [show op i = .setup from Function.extend_apply' action _ _ hi]
      trivial
  usedOnce i j _ _ := runUnique i j

end
end R6.R3.StdTree