import FiberLayout
import CoupledBinding

/-! A concrete retained observation and a uniform sampler even when
the rank of the two anchors varies with the shared state. -/
namespace R6
open Finset ReaderTree
open scoped BigOperators Classical
noncomputable section

abbrev OneBand (F : Type) (k : ℕ) := Fin 16 → Fin k → F
abbrev RawObs (F : Type) {n : ℕ} (J : Finset (Fin n)) :=
  (↥J → Fin 16 → F) × (Fin 12 → F)

variable {F A Z Ω : Type} [Field F] {n k p : ℕ}
variable (α : Fin n → F) (J : Finset (Fin n))

def observeBand (anchors : OneBand F k →+ (Fin 12 → F)) :
    OneBand F k →+ RawObs F J where
  toFun x := (fun j b => ∑ m : Fin k, x b m * (α j.val)^m.val, anchors x)
  map_zero' := by apply Prod.ext <;> simp; rfl
  map_add' x y := by
    apply Prod.ext
    · funext j b
      simp [add_mul, sum_add_distrib]
    · exact map_add anchors x y

def drawFiber {X Y : Type} [AddCommGroup X] [AddCommGroup Y]
    (f : X →+ Y) (x : X) (A : Type) :
    X × A ≃ {z // f z = f x} × (f.range × A) :=
  ((Equiv.prodCongr ((FiberLayout.restore f).symm.trans
     (Equiv.prodComm _ _)) (Equiv.refl A)).trans (Equiv.prodAssoc _ _ _)).trans
       (Equiv.prodCongr (translateFiber f x) (Equiv.refl _))

structure Observation (F : Type) [Field F] (k : ℕ) (Z : Type) where
  anchors : OneBand F k →+ (Fin 12 → F)
  member : OneBand F k
  insertBand : OneBand F k ↪ Z

def sampleBand (o : Observation F k Z) (w : OneBand F k × A) : Z :=
  o.insertBand (drawFiber (observeBand α J o.anchors) o.member A w).1.val

def Observation.sampling [Fintype F] [Fintype A]
    (card : Fintype.card F = p) (gap : J.card + 2 = k)
    (o : Observation F k Z) : FiberSampling p (sampleBand (A := A) α J o) where
  X := OneBand F k
  Y := RawObs F J
  Tape := (observeBand α J o.anchors).range × A
  k := k
  r := J.card
  positive := card ▸ Fintype.card_pos
  gap := gap
  domain := by
    simp only [Nat.card_eq_fintype_card, OneBand, Fintype.card_fun, Fintype.card_fin, card]
    rw [← pow_mul, Nat.mul_comm]
  codomain := by
    simp only [Nat.card_eq_fintype_card, RawObs, Fintype.card_prod, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_coe, card, ← pow_mul, pow_add, le_refl]
  observe := observeBand α J o.anchors
  x := o.member
  draws := drawFiber _ _ _
  separate := fun _ _ h => Subtype.ext (o.insertBand.injective h)

structure AnchorGame {Ω : Type} (event : Ω → Prop) (eps : ℚ) (p k : ℕ)
    {F : Type} [Field F] [Fintype F] {n : ℕ} (α : Fin n → F) (J : Finset (Fin n)) where
  H : Type
  Tape : Type
  Z : Type
  E : Type
  Key : Type
  Answer : Type
  [shared : Fintype H]
  [tapes : Fintype Tape]
  [sharedNE : Nonempty H]
  [tapesNE : Nonempty Tape]
  [field : Field E]
  [finite : Fintype E]
  extension : Fintype.card E = p^6
  obs : H → Observation F k Z
  encode : Z → (Fin 20 → Bool) → E
  injective : Function.Injective encode
  actual : H → Key → Answer
  replies : H → (OneBand F k × Tape) → Key → Answer
  designated : H → (OneBand F k × Tape) → Key → Prop
  clean : H → (OneBand F k × Tape) → Prop
  program : H → (Fin 20 → E) → (OneBand F k × Tape) → ReaderTree Key Answer
  coupling : TableCoupling (Ξ := H × (Fin 20 → E) × (OneBand F k × Tape)) event
    (fun z => actual z.1)
    (fun z => localResponses (actual z.1) (replies z.1 z.2.2) (designated z.1 z.2.2))
    (fun z => designated z.1 z.2.2) (fun z => clean z.1 z.2.2)
    (fun z => program z.1 z.2.1 z.2.2)
  security : (𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v, armFlag (accepts (actual h) (program h u w) ∧
    accepts (actual h) (program h u v) ∧
    Point.mle 20 (encode (sampleBand α J (obs h) w)) u ≠
      Point.mle 20 (encode (sampleBand α J (obs h) v)) u)) ≤ eps

attribute [instance] AnchorGame.shared AnchorGame.tapes AnchorGame.sharedNE
  AnchorGame.tapesNE AnchorGame.field AnchorGame.finite

def AnchorGame.toGame [Fintype F] {event : Ω → Prop} {eps : ℚ}
    (d : AnchorGame event eps p k α J) (card : Fintype.card F = p) (gap : J.card+2=k) :
    CoupledBinding event eps p where
  H := d.H
  W := OneBand F k × d.Tape
  Z := d.Z
  E := d.E
  Key := d.Key
  Answer := d.Answer
  extension := d.extension
  sample h := sampleBand α J (d.obs h)
  fibers h := Observation.sampling α J card gap (d.obs h)
  encode := d.encode
  injective := d.injective
  actual := d.actual
  replies := d.replies
  designated := d.designated
  clean := d.clean
  program := d.program
  coupling := d.coupling
  security := d.security

end
end R6
