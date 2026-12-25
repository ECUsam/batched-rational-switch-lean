import Bounds

/-!
# Honest adaptive prefix on a uniform public compression table

At any fixed comparison, the key and forbidden outputs are determined
by previous reads. The next key may already have been read on a stopped
branch. Extend the choice on those branches by an unused coordinate,
then split off exactly one uniform word. No conditioning on a good prefix.
-/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

structure PrefixPlan (R Key : Type) (N : ℕ) where
  key : Fin N → R → (Key → Word) → Key
  target : Fin N → Fin N → R → (Key → Word) → Word
  causal : ∀ (i : Fin N) (r : R) (a b : Key → Word),
    (∀ l < i, a (key l r a) = b (key l r a)) →
      key i r a = key i r b ∧ ∀ j, target i j r a = target i j r b

namespace PrefixPlan
variable {R Key Ω : Type} {N : ℕ}
variable (d : PrefixPlan R Key N)

def fresh (i : Fin N) (z : R × (Key → Word)) :=
  ∀ l < i, d.key i z.1 z.2 ≠ d.key l z.1 z.2

def hit (i j : Fin N) (z : R × (Key → Word)) :=
  d.fresh i z ∧ z.2 (d.key i z.1 z.2) = d.target i j z.1 z.2

def prior (i : Fin N) (z : R × (Key → Word)) : Finset Key :=
  ((univ : Finset (Fin N)).filter (· < i)).image (fun l => d.key l z.1 z.2)

theorem fresh_iff (i : Fin N) (z : R × (Key → Word)) :
    d.fresh i z ↔ d.key i z.1 z.2 ∉ d.prior i z := by
  unfold prior fresh
  simp only [mem_image,mem_filter,mem_univ,true_and,not_exists,not_and]
  constructor
  · intro h l hl he
    exact h l hl he.symm
  · intro h l hl he
    exact h l hl he.symm

variable [Fintype Key] (big : N < Fintype.card Key)

private theorem spare (i : Fin N) (z : R × (Key → Word)) (h : N < Fintype.card Key) :
    ∃ u, u ∉ d.prior i z := by
  have lt : (d.prior i z).card < (univ : Finset Key).card := by
    unfold prior
    rw [card_univ]
    exact lt_of_le_of_lt (card_image_le.trans (card_filter_le _ _))
      (by rw [card_univ,Fintype.card_fin]; exact h)
  obtain ⟨u,_,hu⟩ := exists_mem_notMem_of_card_lt_card lt
  exact ⟨u,hu⟩

/-- A total fresh selector. Repeated-key branches contribute no hit. -/
def nextKey (big : N < Fintype.card Key) (i : Fin N) (z : R × (Key → Word)) : Key :=
  if d.key i z.1 z.2 ∈ d.prior i z then Classical.choose (d.spare i z big)
    else d.key i z.1 z.2

theorem unused (i : Fin N) (z : R × (Key → Word)) :
    d.nextKey big i z ∉ d.prior i z := by
  unfold nextKey
  split
  · exact Classical.choose_spec (d.spare i z big)
  · assumption

def put (i : Fin N) (z : R × (Key → Word)) (y : Word) : R × (Key → Word) :=
  (z.1, Function.update z.2 (d.nextKey big i z) y)

theorem stable (i : Fin N) (z : R × (Key → Word)) (y : Word) :
    d.nextKey big i (d.put big i z y) = d.nextKey big i z ∧
    ∀ j, d.target i j z.1 (d.put big i z y).2 = d.target i j z.1 z.2 := by
  let u := d.nextKey big i z
  let b := Function.update z.2 u y
  have agree : ∀ l < i, z.2 (d.key l z.1 z.2) = b (d.key l z.1 z.2) := by
    intro l hl
    have hne : d.key l z.1 z.2 ≠ u := by
      intro he
      exact d.unused big i z (mem_image.mpr ⟨l,mem_filter.mpr ⟨mem_univ _,hl⟩,he⟩)
    exact (Function.update_of_ne hne y z.2).symm
  obtain ⟨keyeq,tareq⟩ := d.causal i z.1 z.2 b agree
  have before : d.prior i z = d.prior i (z.1,b) := by
    apply image_congr
    intro l hl
    have hlt := (mem_filter.mp hl).2
    exact (d.causal l z.1 z.2 b (fun j hj => agree j (lt_trans hj hlt))).1
  refine ⟨?_, fun j => (tareq j).symm⟩
  change d.nextKey big i (z.1,b) = d.nextKey big i z
  simp only [nextKey, ← keyeq, ← before]

def blank (i : Fin N) (z : R × (Key → Word)) : Prop := z.2 (d.nextKey big i z) = 0

theorem blank_put (i : Fin N) (z : R × (Key → Word)) :
    d.blank big i (d.put big i z 0) := by
  rw [blank,(d.stable big i z 0).1]
  exact Function.update_self _ _ _

def split (i : Fin N) :
    R × (Key → Word) ≃ {z // d.blank big i z} × Word where
  toFun z := (⟨d.put big i z 0, d.blank_put big i z⟩, z.2 (d.nextKey big i z))
  invFun p := d.put big i p.1.val p.2
  left_inv z := by
    change d.put big i (d.put big i z 0) (z.2 (d.nextKey big i z)) = z
    rw [put,(d.stable big i z 0).1]
    simp [put]
  right_inv := by
    rintro ⟨⟨z,hz⟩,v⟩
    apply Prod.ext
    · apply Subtype.ext
      change d.put big i (d.put big i z v) 0 = z
      rw [put,(d.stable big i z v).1]
      change (z.1,Function.update (Function.update z.2 (d.nextKey big i z) v)
        (d.nextKey big i z) 0) = z
      rw [Function.update_idem, ← show z.2 (d.nextKey big i z) = 0 from hz]
      simp
    · change (d.put big i z v).2 (d.nextKey big i (d.put big i z v)) = v
      rw [(d.stable big i z v).1]
      exact Function.update_self _ _ _

/-- Each comparison at an adaptively selected fresh key admits a uniform
coordinate, because the target depends only on the remaining tape. -/
def coordinate [Fintype R] [Nonempty R] (pack : Ω ≃ R × (Key → Word)) (i j : Fin N) :
    FreshCoordinate Ω (2^256) (fun w => d.hit i j (pack w)) where
  H := {z // d.blank big i z}
  inhabited := by
    obtain ⟨r⟩ := ‹Nonempty R›
    exact ⟨⟨(r,fun _ => 0),rfl⟩⟩
  split := pack.trans (d.split big i)
  target x := d.target i j x.val.1 x.val.2
  hit w h := by
    change (pack w).2 (d.nextKey big i (pack w)) =
      d.target i j (pack w).1 (d.put big i (pack w) 0).2
    rw [(d.stable big i (pack w) 0).2, nextKey,
        ite_eq_right ((d.fresh_iff i _).mp h.1)]
    exact h.2

end PrefixPlan
end
end R6.R3

namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev limit (K n : ℕ) := 2^52 + K*(5*n+1)

variable {T F R Key : Type} {p K n k V L : ℕ} [Field F]

def PrefixPlan.clear {N : ℕ} (d : PrefixPlan R Key N) (i : Fin N)
    (z : R × (Key → Word)) : Prop :=
  ∀ j : Fin N, z.2 (d.key i z.1 z.2) ≠ d.target i j z.1 z.2

/-- The active indices are the actual setup and tree calls. The rest of
the finite range is padding and never contributes to the first exception. -/
structure PrefixRealization (d : Batch T F p K n k V L) (R Key : Type) [Fintype Key] where
  pack : NativeSample T F K k ≃ R × (Key → Word)
  big : limit K n < Fintype.card Key
  plan : PrefixPlan R Key (limit K n)
  active : Fin (limit K n) → Prop
  step : ∀ w, (∀ e, ¬firstRepeat (firstRows T F K k) d.points e w) →
    ∀ i, active i → (∀ l < i, active l → plan.clear l (pack w)) →
      plan.fresh i (pack w)
  finish : ∀ w, (∀ e, ¬firstRepeat (firstRows T F K k) d.points e w) →
    (∀ i, active i → plan.clear i (pack w)) → d.run.separated w

namespace PrefixRealization
variable [Fintype Key] {d : Batch T F p K n k V L}
variable (h : PrefixRealization d R Key)

/-- A first-exception argument. The premise about previous indices is
established by induction and is not a conditional probability assertion. -/
theorem locate (w : NativeSample T F K k) (bad : ¬d.run.separated w) :
    (∃ i : SetupPair K n, h.plan.hit i.1 i.2 (h.pack w)) ∨
    (∃ i, firstRepeat (firstRows T F K k) d.points i w) := by
  by_contra! neg
  apply bad
  refine h.finish w neg.2 ?_
  intro i
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    intro act j hj
    exact neg.1 (i,j) ⟨h.step w neg.2 i act ih,hj⟩

def honest [Fintype F] [Fintype R] [Nonempty R] [Fintype T] [Nonempty T]
    {δ : ℚ} (h : PrefixRealization d R Key) (card : Fintype.card F = p)
    (complete : 1-δ ≤ 𝔼 a, if d.run.accept a then (1:ℚ) else 0) :
    Batch.HonestPrefix d δ where
  card := card
  complete := complete
  output i w := h.plan.hit i.1 i.2 (h.pack w)
  split i := h.plan.coordinate h.big h.pack i.1 i.2
  locate := h.locate

end PrefixRealization
end
end R6.R3
