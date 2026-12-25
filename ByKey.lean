import PrePlan

/-! Concrete raw table layout for the first-snapshot coupling. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1500000
namespace R6.R3.Protocol
open Finset FrozenLog ReaderTree
open scoped Classical
noncomputable section

abbrev Outer (R C E F : Type) (K k : ℕ) :=
  ((R × C) × Pt E) × Msg F K k

abbrev PairTape (R C E F : Type) (K k : ℕ) :=
  (Outer R C E F K k × Hash) × Hash

variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L)
    (i : Block K) (J : Finset (Fin n))

def keyBase : View R C E F K k ≃ Outer R C E F K k × Hash where
  toFun w := ((w.1.1,w.2),w.1.2)
  invFun u := ((u.1.1,u.2),u.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

def keyPlan (u : Outer R C E F K k) : PreRead Key Word := PrePlan.plan d.shape u.2 i J

def keyClean (w : View R C E F K k) : Prop :=
  d.honest.separated w ∧ cost (d.pol w.1.1.1.1) (d.paid w) ≤ V


theorem keyFresh (w : View R C E F K k)
    (ready : (d.shape.schedule w.2 i).ready J w.1.2) :
    PreRead.fresh w.1.2 (d.keyPlan i J (keyBase w).1) = d.erased i J w :=
  PrePlan.plan_fresh d.shape w.2 i J w.1.2 ready

theorem keyMeaning (w : View R C E F K k) :
    d.honest.contained i J w ↔ d.keyClean w ∧ accepts w.1.2 (d.driver.prog w) ∧
      avoids w.1.2 (PreRead.fresh w.1.2 (d.keyPlan i J (keyBase w).1)) (d.driver.prog w) := by
  constructor
  · rintro ⟨⟨ok,sep⟩,subset⟩
    rw [d.keyFresh i J w (d.driver.ready w i J sep)]
    exact ⟨⟨sep,ok.2⟩,ok.1,(d.driver.avoidsMissing w i J (d.budgetReads w ok)).mp subset⟩
  · rintro ⟨⟨sep,charge⟩,ok,miss⟩
    have yes : d.honest.accept w := ⟨ok,charge⟩
    rw [d.keyFresh i J w (d.driver.ready w i J sep)] at miss
    exact ⟨⟨yes,sep⟩,(d.driver.avoidsMissing w i J (d.budgetReads w yes)).mpr miss⟩

def omitted (z : PairTape R C E F K k) :=
  PreRead.fresh z.1.2 (d.keyPlan i J z.1.1)

def mixed (z : PairTape R C E F K k) : View R C E F K k :=
  keyBase.symm (z.1.1,localResponses z.1.2 z.2 (d.omitted i J z))

theorem omitted_eq (z : PairTape R C E F K k) (clean : d.keyClean (d.mixed i J z)) :
    d.omitted i J z = d.erased i J (d.mixed i J z) := by
  have ready := d.driver.ready (d.mixed i J z) i J clean.1
  rw [← d.keyFresh i J _ ready]
  exact (PreRead.sameFresh (d.keyPlan i J z.1.1) z.1.2 z.2).symm

variable [Fintype R] [Fintype C] [Fintype E] [Fintype F]

def byKey : TableCoupling (Ξ := PairTape R C E F K k)
    (d.honest.contained i J) (fun z => z.1.2)
    (fun z => localResponses z.1.2 z.2 (d.omitted i J z))
    (d.omitted i J) (fun z => d.keyClean (d.mixed i J z))
    (fun z => d.driver.prog (d.mixed i J z)) where
  X := Outer R C E F K k
  L := Unit
  R := Unit
  base := keyBase
  plan := d.keyPlan i J
  clean u a := d.keyClean (keyBase.symm (u,a))
  honest u a := d.driver.prog (keyBase.symm (u,a))
  meaning u a := d.keyMeaning i J (keyBase.symm (u,a))
  layout := (Equiv.prodAssoc _ _ _).symm
  publicCoord _ _ _ _ := rfl
  chosen _ _ _ _ := rfl
  idealCoord _ _ _ _ := rfl
  cleanCoord _ _ _ _ := Iff.rfl
  readerCoord _ _ _ _ := rfl

end
end R6.R3.Protocol
