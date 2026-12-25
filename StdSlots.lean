import ForestPrefix

/-! Exact slots for a height 17 Standard tree. Slots 0 through 17
initialize layers, then each root occupies 655361 consecutive calls. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

abbrev N := limit 128 131072
abbrev cap := 18 + 128*655361
abbrev Root := Fin 128
abbrev Col := Fin 131072
abbrev Band := Label 128 131072
abbrev Loc := Fin N
abbrev A := 18*131072

def width (h : ℕ) := 2^(17-h)

theorem bounds (h : ℕ) : 0 < width h ∧ width h ≤ 131072 :=
  ⟨Nat.pow_pos (by decide),Nat.pow_le_pow_right (n:=2) (i:=17-h) (j:=17)
    (by decide) (Nat.sub_le ..)⟩

theorem half {h : ℕ} (hh : h < 17) : width h = width (h+1)*2 := by
  unfold width
  rw [← pow_succ,show 17-(h+1)+1=17-h by omega]

theorem shrink {h l : ℕ} (h₁ : h < l) : width l ≤ width (h+1) :=
  Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left h₁ 17)

inductive Call where
  | read (b : Fin 4) (r : Root) (j : Col)
  | node (r : Root) (h : ℕ) (hh : h < 17) (j : ℕ) (hj : j < width (h+1))
  | first (r : Root)
  | last (r : Root)

def Call.root : Call → Root
  | .read _ r _ | .node r .. | .first r | .last r => r

def Call.off : Call → ℕ
  | .read b _ j => 4*j.val + b.val
  | .node _ h _ j _ => 655360 - width h + j
  | .first _ => 655359
  | .last _ => 655360

theorem nodeBounds {h j : ℕ} (hh : h < 17) (hj : j < width (h+1)) :
    524288 ≤ 655360 - width h + j ∧ 655360 - width h + j < 655359 := by
  have b := bounds h
  have t := half hh
  omega

theorem Call.lt (u : Call) : u.off < 655361 := by
  cases u with
  | read b r j => simp only [off]; omega
  | node r h hh j hj => exact lt_trans (nodeBounds hh hj).2 (by decide)
  | _ => simp [off]

theorem notSame {h l j t : ℕ} (hh : h < 17) (hj : j < width (h+1))
    (hl : l < 17) (ht : t < width (l+1))
    (eq : 655360 - width h + j = 655360 - width l + t) : h = l ∧ j = t := by
  have bh := bounds h
  have bl := bounds l
  rcases lt_trichotomy h l with e|e|e
  · have := shrink e
    have := half hh
    omega
  · subst l; omega
  · have := shrink e
    have := half hl
    omega

theorem identity (u v : Call) (hr : u.root = v.root) (ho : u.off = v.off) : u = v := by
  rcases u with ⟨b,r,j⟩|⟨r,h,hh,j,hj⟩|⟨r⟩|⟨r⟩ <;>
    rcases v with ⟨a,s,t⟩|⟨s,l,hl,t,ht⟩|⟨s⟩|⟨s⟩ <;>
    simp only [Call.root,Call.off] at hr ho <;> subst s
  all_goals try rfl
  all_goals try have ub := nodeBounds hh hj
  all_goals try have vb := nodeBounds hl ht
  all_goals try omega
  · have ej : j = t := by
      apply Fin.ext
      rcases Nat.lt_trichotomy j.val t.val with g|g|g
      · exfalso; omega
      · exact g
      · exfalso; omega
    have ea : b = a := by omega
    rw [ea,ej]
  · obtain ⟨e,f⟩ := notSame hh hj hl ht ho
    subst_vars; rfl

def slot : Call ↪ Loc where
  toFun u := ⟨18 + u.root.val * 655361 + u.off, by
    have := u.lt
    unfold N limit
    omega⟩
  inj' := by
    intro u v e
    change (⟨18 + u.root.val * 655361 + u.off,_⟩ : Loc) = ⟨18 + v.root.val * 655361 + v.off,_⟩ at e
    have ho : 18 + u.root.val * 655361 + u.off = 18 + v.root.val * 655361 + v.off := congrArg Fin.val e
    have hu := u.lt
    have hv := v.lt
    have he : u.root = v.root := by
      apply Fin.ext
      rcases Nat.lt_trichotomy u.root.val v.root.val with g|g|g
      · exfalso; omega
      · exact g
      · exfalso; omega
    rw [he] at ho
    exact identity u v he (by omega)

theorem slot_eq (u : Call) : (slot u).val = 18 + u.root.val * 655361 + u.off := rfl

theorem live (u : Call) : 18 ≤ (slot u).val ∧ (slot u).val < cap := by
  have := u.lt
  rw [slot_eq]
  unfold cap
  omega

def atNode (r : Root) : (h : ℕ) → h ≤ 17 → (j : ℕ) → j < width h → Call
  | 0, _, j, hj => .read 3 r ⟨j,hj⟩
  | h+1, hh, j, hj => .node r h hh j hj

theorem nodeBefore (r : Root) (h : ℕ) (hh : h < 17) (j : ℕ) (hj : j < width (h+1))
    (t : ℕ) (ht : t < width h) :
    slot (atNode r h hh.le t ht) < slot (.node r h hh j hj) := by
  rw [Fin.lt_def,slot_eq,slot_eq]
  cases h with
  | zero =>
    have lim : t < 131072 := ht
    have := nodeBounds hh hj
    simp only [atNode,Call.root,Call.off]; omega
  | succ h =>
    have bh := bounds h
    have bl := bounds (h+1)
    have eq := half (show h < 17 by omega)
    simp only [atNode,Call.root,Call.off]; omega

theorem atNode_inj (r s : Root) (h l : ℕ) (hh : h ≤ 17) (hl : l ≤ 17)
    (j t : ℕ) (hj : j < width h) (ht : t < width l)
    (e : atNode r h hh j hj = atNode s l hl t ht) : r = s ∧ h = l ∧ j = t := by
  cases h <;> cases l <;> simp only [atNode,Call.read.injEq,Call.node.injEq,
    reduceCtorEq] at e <;> grind

end
end R6.R3.StdTree