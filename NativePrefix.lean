import PrefixMachine

/-! Typed native compression prefix. Prefix regularity follows
from first-exception comparisons, without assuming fresh public reads. -/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {T R Key Bytes F : Type} {N A K n k V L p : ℕ}

namespace Machine
variable (d : Machine R Key Bytes F N A K n)

theorem ready {v : Fin N → Word} (i : Fin N) (hi : d.g.active i)
    (earlier : ∀ l < i, d.g.OK v l) :
    d.g.earlier ((d.op i).addr d.cell) (d.g.OK v) ∧ (d.op i).ordered (d.g.OK v) := by
  constructor
  · have ha := d.addrOrder i hi
    cases e : (d.op i).addr d.cell <;> rw [e] at ha
    · trivial
    · exact earlier _ ha
    · exact ⟨earlier _ ha.1,fun a => ⟨(ha.2 a).1,earlier _ (ha.2 a).2⟩⟩
  · have hb := d.bodyOrder i hi
    cases e : d.op i <;> rw [e] at hb
    · trivial
    · trivial
    · exact ⟨earlier _ hb.1,earlier _ hb.2⟩
    · exact earlier _ hb
    · trivial

theorem fresh {z : R × (Key → Word)} (no : d.NoRepeat z.1)
    (i : Fin N) (hi : d.g.active i)
    (early : ∀ l < i, d.g.active l → d.plan.clear l z) :
    d.plan.fresh i z := by
  intro j hj e
  have hj' := d.g.downward i hi j hj
  have prev : ∀ l < i, d.g.OK (d.values z) l := by
    intro l hl
    have h := d.g.downward i hi l hl
    exact ⟨h,early l hl h⟩
  obtain ⟨si,bi⟩ := d.ready i hi prev
  obtain ⟨sj,bj⟩ := d.ready j hj' (fun l h => prev l (lt_trans h hj))
  change d.key i z.1 z.2 = d.key j z.1 z.2 at e
  rw [d.render i hi z,d.render j hj' z] at e
  have he := d.blk.pair.injective e
  have ht := d.tagEq (i := i) (j := j) no _ _ (d.valid i hi) (d.valid j hj')
    si sj bi bj (congrArg Prod.fst he) (congrArg Prod.snd he)
  exact hj.ne (d.usedOnce i j hi hj' ht).symm

def sound (z : R × (Key → Word)) : Prop :=
  ∀ i, d.g.active i → d.plan.clear i z

theorem outputDistinct {z : R × (Key → Word)} (h : d.sound z) {i j : Fin N}
    (hi : d.g.active i) (hj : d.g.active j)
    (e : d.values z i = d.values z j) : i = j :=
  d.g.val_inj (v := d.values z) ⟨hi,h i hi⟩ ⟨hj,h j hj⟩ e

theorem keyDistinct {z : R × (Key → Word)} (h : d.sound z) {i j : Fin N}
    (hi : d.g.active i) (hj : d.g.active j)
    (e : d.key i z.1 z.2 = d.key j z.1 z.2) : i = j :=
  d.outputDistinct h hi hj (congrArg z.2 e)

theorem identifies {z : R × (Key → Word)} (h : d.sound z) {i j : Fin N}
    (hi : d.g.active i) (hj : d.g.active j)
    (e : d.g.atState (d.values z) ((d.op i).addr d.cell) =
      d.g.atState (d.values z) ((d.op j).addr d.cell)) :
    (d.op i).addr d.cell = (d.op j).addr d.cell := by
  have all (u : Fin N) (hu : d.g.active u) : ∀ l < u, d.g.OK (d.values z) l :=
    fun l hlt => let hh := d.g.downward u hu l hlt; ⟨hh,h l hh⟩
  exact d.g.start_inj (d.ready i hi (all i hi)).1 (d.ready j hj (all j hj)).1 e

end Machine

variable [Field F]
abbrev NativeMachine (R Key Bytes F : Type) (K n A : ℕ) :=
  Machine R Key Bytes F (limit K n) A K n

/-- Deterministic correspondence of the opcode addresses to the typed
replay model. No probabilistic witness is supplied by the caller. -/
structure NativePrefix (d : Batch T F p K n k V L) (R Key Bytes : Type)
    (A : ℕ) [Fintype Key] where
  pack : NativeSample T F K k ≃ R × (Key → Word)
  big : limit K n < Fintype.card Key
  m : NativeMachine R Key Bytes F K n A
  leaf : Label K n ↪ Fin (limit K n)
  live : ∀ l, m.g.active (leaf l)
  first : ∀ c, m.op (leaf (0,c)) = .first c
  later : ∀ (b : Fin 4) (c : Coord K n), b ≠ 0 →
    m.op (leaf (b,c)) = .next (leaf (b-1,c)) (some (b,c))
  data : ∀ w l, m.piece (pack w).1 l =
    payload (code K k d.points d.injective) w.2 l.1 l.2
  states : ∀ w l, m.g.atState (m.values (pack w)) ((m.op (leaf l)).addr m.cell) =
    incoming (code K k d.points d.injective) (d.oracle w.1) w.2 l.1 l.2
  regular : ∀ w, m.sound (pack w) → d.regular w

namespace NativePrefix
variable [Fintype Key] {d : Batch T F p K n k V L} (r : NativePrefix d R Key Bytes A)

theorem noRepeat (w : NativeSample T F K k)
    (h : ∀ e, ¬firstRepeat (firstRows T F K k) d.points e w) :
    r.m.NoRepeat (r.pack w).1 := by
  rintro ⟨i,j⟩ ⟨u,v⟩ eq he
  change j = v at eq
  subst v
  by_cases same : i = u
  · rw [same]
  rw [r.data,r.data] at he
  let pair : FirstPair K n := (j,⟨{i,u},mem_powersetCard.mpr
    ⟨subset_univ _,card_pair same⟩⟩)
  exfalso
  apply h pair
  intro x hx y hy
  change x ∈ ({i,u} : Finset (Fin K)) at hx
  change y ∈ ({i,u} : Finset (Fin K)) at hy
  simp only [mem_insert,mem_singleton] at hx hy
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl
  · rfl
  · exact he
  · exact he.symm
  · rfl

theorem sameAddr {w : NativeSample T F K k} {a b : Fin 4} {c f : Coord K n}
    (h : r.m.sound (r.pack w))
    (e : incoming (code K k d.points d.injective) (d.oracle w.1) w.2 a c =
         incoming (code K k d.points d.injective) (d.oracle w.1) w.2 b f) :
    (a = 0 ∧ b = 0 ∧ c.2 = f.2) ∨ (a,c) = (b,f) := by
  have ha := r.m.identifies h (r.live (a,c)) (r.live (b,f))
    ((r.states w (a,c)).trans (e.trans (r.states w (b,f)).symm))
  by_cases ea : a = 0 <;> by_cases eb : b = 0
  · subst a; subst b
    rw [r.first,r.first] at ha
    exact Or.inl ⟨rfl,rfl,r.m.cell.injective (Addr.layer.inj ha)⟩
  · subst a
    rw [r.first,r.later b f eb] at ha
    contradiction
  · subst b
    rw [r.later a c ea,r.first] at ha
    contradiction
  · rw [r.later a c ea,r.later b f eb] at ha
    have prior := r.leaf.injective (Addr.linked.inj ha)
    have m : a-1 = b-1 := congrArg Prod.fst prior
    have ab : a = b := sub_left_injective m
    have cf : c = f := congrArg Prod.snd prior
    exact Or.inr (Prod.ext ab cf)

theorem separated (w : NativeSample T F K k)
    (no : ∀ e, ¬firstRepeat (firstRows T F K k) d.points e w)
    (ok : r.m.sound (r.pack w)) : d.run.separated w := by
  refine ⟨r.regular w ok,?_,?_⟩
  · rintro ⟨a,c⟩ ⟨b,f⟩ he
    rcases r.sameAddr ok (congrArg Prod.fst he) with ⟨ea,eb,eq⟩|eq
    · change a = 0 at ea
      change b = 0 at eb
      subst a; subst b
      have data := congrArg Prod.snd he
      exact Prod.ext rfl (r.noRepeat w no c f eq
        ((r.data w (0,c)).trans (data.trans (r.data w (0,f)).symm)))
    · exact eq
  · intro a c b f he hi
    rcases r.sameAddr ok he with ⟨ea,eb,eq⟩|eq
    · exact Prod.ext (ea.trans eb.symm) (Prod.ext (hi ea) eq)
    · exact eq

def toRealization : PrefixRealization d R Key where
  pack := r.pack
  big := r.big
  plan := r.m.plan
  active := r.m.g.active
  step w no := r.m.fresh (r.noRepeat w no)
  finish := r.separated

end NativePrefix
end
end R6.R3
