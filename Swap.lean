import Execution
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000
namespace R6.R3.Protocol
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
  (d : Protocol R C E F p K n k V L)
  (i : Block K) (J : Finset (Fin n))

def ideal (w : View R C E F K k) (h : Spare n Word) : View R C E F K k :=
  ((w.1.1,d.shape.idealAt w.2 i J w.1.2 h),w.2)

def pass (w : View R C E F K k) (h : Spare n Word) : Prop :=
  (d.shape.schedule w.2 i).ready J w.1.2 ∧
    d.honest.contained i J (d.ideal i J w h)

def erased (v : View R C E F K k) := removed J (d.driver.site v i)

theorem off (w : View R C E F K k) (h : Spare n Word)
    (ok : d.pass i J w h) (q : Key) (hq : ¬ d.erased i J (d.ideal i J w h) q) :
    (d.ideal i J w h).1.2 q = w.1.2 q := by
  have eq := (Schedule.unchanged J w.1.2 h (d.shape.schedule w.2 i) ok.1).1
  change ¬ removed J ((d.shape.schedule w.2 i).site (d.shape.idealAt w.2 i J w.1.2 h)) q at hq
  unfold Shape.idealAt at hq
  rw [eq] at hq
  exact keep _ _ _ _ hq

theorem replayed (w : View R C E F K k) (h : Spare n Word)
    (ok : d.pass i J w h) :
    accepts w.1.2 (d.driver.prog (d.ideal i J w h)) ∧
    visits (d.ideal i J w h).1.2 (d.driver.prog (d.ideal i J w h)) =
      visits w.1.2 (d.driver.prog (d.ideal i J w h)) := by
  have av := (d.driver.avoidsMissing _ i J (d.budgetReads _ ok.2.1.1)).mp ok.2.2
  exact ⟨(ReaderTree.replay (d.off i J w h ok) _ av).mp ok.2.1.1.1,
    sameVisits (d.off i J w h ok) _ av⟩

def swap (s : View R C E F K k × Spare n Word) : View R C E F K k × Spare n Word :=
  let t := ((d.shape.schedule s.1.2 i).equiv J) (s.1.1.2,s.2)
  (((s.1.1.1,t.1),s.1.2),t.2)

omit [NeZero n] in
theorem involution : Function.Involutive (d.swap i J) := by
  rintro ⟨⟨⟨z,a⟩,m⟩,h⟩
  exact congrArg (fun t : Hash × Spare n Word => (((z,t.1),m),t.2))
    (Schedule.twice J (d.shape.schedule m i) (a,h))

def switchEquiv := Equiv.mk (d.swap i J) (d.swap i J) (d.involution i J) (d.involution i J)

theorem switches (w : View R C E F K k) (h : Spare n Word)
    (ok : d.honest.contained i J w) :
    d.pass i J (d.swap i J (w,h)).1 (d.swap i J (w,h)).2 := by
  let s := d.shape.schedule w.2 i
  have hr : s.ready J w.1.2 := d.driver.ready w i J ok.1.2
  obtain ⟨ha,hp⟩ := Schedule.unchanged J w.1.2 h s hr
  have hs : d.swap i J (w,h) =
      (((w.1.1,patched J (s.site w.1.2) w.1.2 h),w.2),surplus J (s.site w.1.2) w.1.2 h) := by
    have eq : (s.equiv J) (w.1.2,h) =
        (patched J (s.site w.1.2) w.1.2 h,surplus J (s.site w.1.2) w.1.2 h) :=
      ite_eq_left hr
    exact congrArg (fun t : Hash × Spare n Word => (((w.1.1,t.1),w.2),t.2)) eq
  rw [hs]
  constructor
  · change s.ready J (patched J (s.site w.1.2) w.1.2 h)
    unfold Schedule.ready
    rw [ha,hp]
    exact hr
  · change d.honest.contained i J
      ((w.1.1,patched J (s.site (patched J (s.site w.1.2) w.1.2 h))
       (patched J (s.site w.1.2) w.1.2 h) (surplus J (s.site w.1.2) w.1.2 h)),w.2)
    rw [ha,twiceTable]
    exact ok

theorem monotone {A B : Prop} (h : A → B) : armFlag A ≤ armFlag B := by
  by_cases a : A
  · simp [armFlag,a,h a]
  · simp only [armFlag,a,ite_false]
    split <;> simp

variable [Fintype R] [Fintype C] [Fintype E] [Fintype F] [Nonempty R] [Nonempty C]
omit [Nonempty R] [Nonempty C] in
theorem marginal :
    hitMass d.honest.good d.honest.access i J ≤
      𝔼 w, 𝔼 h, armFlag (d.pass i J w h) := by
  let f (s : View R C E F K k × Spare n Word) := armFlag (d.pass i J s.1 s.2)
  calc
    _ = 𝔼 s : View R C E F K k × Spare n Word, armFlag (d.honest.contained i J s.1) := by
      rw [← univ_product_univ,expect_product]
      simp only [Fintype.expect_const]
      unfold hitMass
      apply expect_congr rfl
      intro w _
      by_cases hh : d.honest.contained i J w
      · rw [ite_eq_left (show d.honest.good w ∧ d.honest.access i w ⊆ J from hh)]
        simp [armFlag,hh]
      · rw [ite_eq_right (show ¬ (d.honest.good w ∧ d.honest.access i w ⊆ J) from hh)]
        simp [armFlag,hh]
    _ ≤ 𝔼 s, f (d.switchEquiv i J s) := by
      apply expect_le_expect
      intro t _
      exact monotone (d.switches i J t.1 t.2)
    _ = 𝔼 s, f s := Fintype.expect_equiv (d.switchEquiv i J) _ _ (fun _ => rfl)
    _ = _ := by rw [← univ_product_univ,expect_product]

end
end R6.R3.Protocol