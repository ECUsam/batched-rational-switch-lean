import Experiment
import SnapshotPath
/-! Public table / per-label spare coordinates. An exchange is made only where
the selected addresses are fresh and injective. Its extension to all tapes
is an involution, including prefixes with a repeated key. -/
namespace R6.R3
open Finset FrozenLog
open scoped Classical BigOperators
noncomputable section
variable {A B : Type} {n : ℕ}
abbrev Spare (n : ℕ) (B : Type) := Fin n → B
variable (J : Finset (Fin n)) (addr : Fin n → A) (pub : A → B) (h : Spare n B)
def patched (a : A) : B :=
  if hq : removed J addr a then h hq.choose else pub a

theorem keep {a : A} (ha : ¬ removed J addr a) :
    patched J addr pub h a = pub a := by simp [patched,ha]

theorem takeAt (hu : Function.Injective addr) (i : Fin n) (hi : i ∉ J) :
    patched J addr pub h (addr i) = h i := by
  have hp : removed J addr (addr i) := ⟨i,hi,rfl⟩
  simp only [patched,dite_eq_left hp,hu hp.choose_spec.2]

def surplus (i : Fin n) : B := if i ∈ J then h i else pub (addr i)

theorem twiceTable :
    patched J addr (patched J addr pub h) (surplus J addr pub h) = pub := by
  funext a
  by_cases hp : removed J addr a
  · simp only [patched,dite_eq_left hp,surplus,ite_eq_right hp.choose_spec.1,hp.choose_spec.2]
  · rw [keep _ _ _ _ hp,keep _ _ _ _ hp]

theorem twiceSpare (hu : Function.Injective addr) :
    surplus J addr (patched J addr pub h) (surplus J addr pub h) = h := by
  funext j
  by_cases hj : j ∈ J
  · simp [surplus,hj]
  · simp only [surplus,ite_eq_right hj,takeAt J addr pub h hu j hj]

/-- The prefix log determines a row of distinct addresses. -/
structure Schedule (A B : Type) (n : ℕ) where
  site : (A → B) → Fin n → A
  prior : (A → B) → A → Prop
  stable : ∀ a b, (∀ q, prior a q → b q = a q) →
    site b = site a ∧ prior b = prior a

namespace Schedule
variable (s : Schedule A B n)
def ready (J : Finset (Fin n)) (a : A → B) :=
  Function.Injective (s.site a) ∧ ∀ j, j ∉ J → ¬s.prior a (s.site a j)
theorem unchanged (ok : s.ready J pub) :
    s.site (patched J (s.site pub) pub h) = s.site pub ∧
    s.prior (patched J (s.site pub) pub h) = s.prior pub := by
  apply s.stable
  intro q hq
  apply keep
  rintro ⟨j,hj,rfl⟩
  exact ok.2 j hj hq

def exchange (J : Finset (Fin n)) (v : (A → B) × Spare n B) :=
  if s.ready J v.1 then
    (patched J (s.site v.1) v.1 v.2,surplus J (s.site v.1) v.1 v.2)
  else v

theorem twice : Function.Involutive (s.exchange J) := by
  rintro ⟨a,b⟩
  by_cases hr : s.ready J a
  · obtain ⟨he,hp⟩ := unchanged J a b s hr
    have hr' : s.ready J (patched J (s.site a) a b) := by
      unfold ready
      rw [he,hp]
      exact hr
    simp only [exchange,ite_eq_left hr,ite_eq_left hr',he,twiceTable,twiceSpare J _ _ _ hr.1]
  · simp [exchange,hr]

def equiv (J : Finset (Fin n)) : (A → B) × Spare n B ≃ (A → B) × Spare n B :=
  ⟨s.exchange J,s.exchange J,twice J s,twice J s⟩

/-- Only the true event has to be clean. We never condition the tape on it. -/
theorem transport [Fintype A] [Fintype B] [Nonempty B]
    (E : (A → B) → Prop) (G : (A → B) → Spare n B → Prop)
    (ok : ∀ a, E a → s.ready J a)
    (lift : ∀ a b, E a → G (patched J (s.site a) a b) (surplus J (s.site a) a b)) :
    (𝔼 a, armFlag (E a)) ≤ 𝔼 a, 𝔼 b, armFlag (G a b) := by
  calc
    _ = 𝔼 z : (A → B) × Spare n B, armFlag (E z.1) := by
      rw [← univ_product_univ,expect_product]
      simp
    _ ≤ 𝔼 z : (A → B) × Spare n B,
          armFlag (G ((s.equiv J) z).1 ((s.equiv J) z).2) := by
      apply expect_le_expect
      rintro ⟨a,b⟩ _
      by_cases ha : E a
      · have hc := lift a b ha
        change armFlag (E a) ≤ armFlag (G (s.exchange J (a,b)).1 (s.exchange J (a,b)).2)
        simp [exchange,ok a ha,armFlag,ha,hc]
      · simp only [armFlag,ha,ite_false]
        split <;> simp
    _ = 𝔼 z : (A → B) × Spare n B, armFlag (G z.1 z.2) :=
      Fintype.expect_equiv (s.equiv J) _ _ fun _ => rfl
    _ = _ := by rw [← univ_product_univ,expect_product]

end Schedule
end
end R6.R3
