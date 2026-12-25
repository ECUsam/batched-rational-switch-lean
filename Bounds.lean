import Experiment
import RSFresh

/-! Integer conclusions for the two native fields.
S and B are separate implications. No binding game is needed in S,
and no snapshot extractor is assumed in B. -/
namespace R6
open Finset
open scoped Classical BigOperators
noncomputable section

variable {T F : Type} [Field F] {K n k L V p : ℕ}
def firstRows (T F : Type) (K k : ℕ) :
    NativeSample T F K k ≃ (T × Rows K k F × Rows K k F × Rows K k F) × Rows K k F where
  toFun | (t,x,y,z,w) => ((t,y,z,w),x)
  invFun | ((t,y,z,w),x) => (t,x,y,z,w)
  left_inv _ := rfl
  right_inv _ := rfl

namespace Batch
variable [Fintype T] [Fintype F] [Nonempty T]

/-- The actual first-band repeats are evaluated on the original messages.
Only first-exception output comparisons need fresh coordinate certificates. -/
structure HonestPrefix (d : Batch T F p K n k V L) (δ : ℚ) where
  card : Fintype.card F = p
  complete : 1-δ ≤ 𝔼 a, if d.run.accept a then (1:ℚ) else 0
  output : SetupPair K n → NativeSample T F K k → Prop
  split : ∀ i, FreshCoordinate _ (2^256) (output i)
  locate : ∀ w, ¬d.run.separated w → (∃ i, output i w) ∨
      (∃ i, firstRepeat (firstRows T F K k) d.points i w)

def HonestPrefix.conditions {d : Batch T F p K n k V L} {δ : ℚ}
    (h : HonestPrefix d δ) (hk : 0 < k) : Conditions d δ where
  card := h.card
  complete := h.complete
  prefixReads := FreshBudget.ofRS (firstRows T F K k) h.card hk d.points
    h.output h.split h.locate

abbrev Fixed (T F : Type) [Field F] (p L : ℕ) :=
  Batch T F p 128 131072 16384 (2^40) L

abbrev Snapshots (d : Fixed T F p L) :=
  ∀ i (J : Finset (Fin 131072)), J.card = 42199 →
    CoupledSnapshot (d.run.contained i J) eS 42199 42200

abbrev Bindings (d : Fixed T F p L) :=
  ∀ i (J : Finset (Fin 131072)), J.card = 16382 →
    CoupledBinding (d.run.contained i J) eB p

variable {d : Fixed T F p L}

theorem snapshotFixed (h : HonestPrefix d (1/100)) (games : Snapshots d) :
    (1-1/100-delta 128 131072 p) - eS / rho 131072 42199 54 ≤
      cost 128 L (2^40) p 27648 :=
  firstSnapshot (s := 54) (r := 42199) (threshold := 42200)
    (h.conditions (by decide)) (by decide) (by decide) (by decide) (by decide) games

theorem bindingFixed (hp : p = 2013265921 ∨ p = 2130706433)
    (h : HonestPrefix d (1/100)) (games : Bindings d) :
    (1-1/100-delta 128 131072 p) - eCap / rho 131072 16382 14 ≤
      cost 128 L (2^40) p 7168 :=
  twoBindings (s := 14) (r := 16382) (h.conditions (by decide))
    (by decide) (by decide) (by decide) (by unfold eCap; decide +kernel) (capB hp) games

theorem babySnapshotBits {d : Fixed T F 2013265921 L}
    (h : HonestPrefix d (1/100)) (games : Snapshots d) :
    12636634 ≤ L :=
  babyS (L := L) (snapshotFixed h games) (massS (Or.inl rfl))

theorem koalaSnapshotBits {d : Fixed T F 2130706433 L}
    (h : HonestPrefix d (1/100)) (games : Snapshots d) :
    12672817 ≤ L :=
  koalaS (L := L) (snapshotFixed h games) (massS (Or.inr rfl))

theorem babyBindingBits {d : Fixed T F 2013265921 L}
    (h : HonestPrefix d (1/100)) (games : Bindings d) :
    3185030 ≤ L :=
  babyB (L := L) (bindingFixed (Or.inl rfl) h games) (massB (Or.inl rfl))

theorem koalaBindingBits {d : Fixed T F 2130706433 L}
    (h : HonestPrefix d (1/100)) (games : Bindings d) :
    3194411 ≤ L :=
  koalaB (L := L) (bindingFixed (Or.inr rfl) h games) (massB (Or.inr rfl))

end Batch
end
end R6
