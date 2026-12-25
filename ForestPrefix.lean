import ForestRegular
import NativePrefix
import Readback

/-! Relating one causal compression schedule to the complete, ordered
R3 setup and forest. The correspondence is a deterministic statement
about the layout only and makes no assumptions on oracle freshness. -/
namespace R6.R3
open scoped Classical
noncomputable section

variable {R E F : Type} [Field F] {p K n k V L height A : ℕ}

def packWorld : World R E F K k ≃ ((R × Pt E) × Msg F K k) × Hash where
  toFun | ((z,a),x) => ((z,x),a)
  invFun | ((z,x),a) => ((z,a),x)
  left_inv _ := rfl
  right_inv _ := rfl

variable [NeZero n]

/-- Every physical call has a slot in the causal schedule. For nonleaf
calls only existence of a slot outside the leaf range is required. -/
structure ForestPrefix (d : Driver R E F p K n k V L) (setup : List Key)
    (cfg : Hash → Merkle.Params) (height A : ℕ) where
  small : limit K n < 2^512
  m : NativeMachine ((R × Pt E) × Msg F K k) Key Raw F K n A
  raw : ∀ z, m.blk.pair z = z
  leaf : Label K n ↪ Fin (limit K n)
  live : ∀ l, m.g.active (leaf l)
  first : ∀ c, m.op (leaf (0,c)) = .first c
  later : ∀ (b : Fin 4) (c : Coord K n), b ≠ 0 →
    m.op (leaf (b,c)) = .next (leaf (b-1,c)) (some (b,c))
  data : ∀ z l, m.piece z l =
    payload (code K k d.shape.α d.shape.inj) z.2 l.1 l.2
  member : ∀ z a l, m.key (leaf l) z a = d.shape.addr z.2 a l.1 l.2
  extra : ∀ z a q, q ∈ setup ∨ (∃ r, q ∈ Merkle.upper d.shape z.2 a (cfg a) r height) →
    ∃ i, m.g.active i ∧ (∀ l, leaf l ≠ i) ∧ m.key i z a = q

namespace ForestPrefix
variable {d : Driver R E F p K n k V L} {setup : List Key} {cfg : Hash → Merkle.Params}
  (r : ForestPrefix d setup cfg height A)

theorem seen (z : (R × Pt E) × Msg F K k) (a : Hash) (q : Key)
    (hq : q ∈ setup ++ Merkle.forest d.shape z.2 a (cfg a) height) :
    ∃ i, r.m.g.active i ∧ r.m.key i z a = q := by
  have ext (h : q ∈ setup ∨ (∃ t, q ∈ Merkle.upper d.shape z.2 a (cfg a) t height)) :
      ∃ i, r.m.g.active i ∧ r.m.key i z a = q := by
    obtain ⟨i,hi,_,e⟩ := r.extra z a q h
    exact ⟨i,hi,e⟩
  rcases List.mem_append.mp hq with h|h
  · exact ext (.inl h)
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp h
  rw [Merkle.keys_eq] at ht
  rcases List.mem_append.mp ht with h|h
  · obtain ⟨j,_,hj⟩ := List.mem_flatMap.mp h
    have band (b : Fin 4) : ∃ i, r.m.g.active i ∧
        r.m.key i z a = d.shape.addr z.2 a b (t,j) :=
      ⟨r.leaf (b,t,j),r.live _,r.member z a (b,t,j)⟩
    simp only [Merkle.leaf,List.mem_cons,List.not_mem_nil,or_false] at hj
    rcases hj with rfl|rfl|rfl|rfl
    · exact band 0
    · exact band 1
    · exact band 2
    · exact band 3
  · exact ext (.inr ⟨t,h⟩)

theorem regular (z : (R × Pt E) × Msg F K k) (a : Hash)
    (h : r.m.sound (z,a)) : ForestRegular d.shape setup cfg height z.2 a := by
  have out (l : Label K n)
      (he : d.shape.addr z.2 a l.1 l.2 ∈ setup ∨
        (∃ t, d.shape.addr z.2 a l.1 l.2 ∈ Merkle.upper d.shape z.2 a (cfg a) t height)) :
      False := by
    obtain ⟨i,hi,neq,eq⟩ := r.extra z a _ he
    exact neq l (r.m.keyDistinct h (r.live l) hi ((r.member z a l).trans eq.symm))
  refine ⟨?_,fun b c e => out (b,c) (.inl e),fun b c t e => out (b,c) (.inr ⟨t,e⟩)⟩
  intro q hq t ht eq
  obtain ⟨i,hi,rfl⟩ := r.seen z a q hq
  obtain ⟨j,hj,rfl⟩ := r.seen z a t ht
  rw [r.m.outputDistinct h hi hj eq]

def toNative (early : d.shape.setup ∈ setup)
    (reg : ∀ w, d.regular w ↔ ForestRegular d.shape setup cfg height w.2 w.1.2) :
    NativePrefix d.batch ((R × Pt E) × Msg F K k) Key Raw A where
  pack := packWorld
  big := by
    simp only [Key,Word,Raw,Fintype.card_prod,Fintype.card_fin]
    exact lt_of_lt_of_le r.small (Nat.le_mul_of_pos_left _ (by decide +kernel))
  m := r.m
  leaf := r.leaf
  live := r.live
  first := r.first
  later := r.later
  data w l := r.data _ l
  states := by
    intro w l
    have hm := r.member (packWorld w).1 (packWorld w).2 l
    rw [r.m.render _ (r.live l) (packWorld w),Machine.eval,r.raw] at hm
    exact congrArg Prod.fst hm
  regular := by
    intro w h
    have hh := r.regular (packWorld w).1 (packWorld w).2 h
    exact ⟨(reg w).mpr hh, fun b c eq => hh.2.1 b c (eq.symm ▸ early)⟩

end ForestPrefix
end
end R6.R3