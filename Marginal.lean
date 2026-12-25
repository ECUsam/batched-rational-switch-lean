import Arms
import Hyper
import Retain

/-! From individual experiments for fixed J to coverage of the same honest sample. -/
namespace R6
open Finset
open scoped Classical BigOperators
noncomputable section

variable {Ω I : Type} [Fintype Ω] [Fintype I] {n k s r : ℕ}
variable (A : Ω → Prop) (D : I → Ω → Finset (Fin n))

def hitMass (i : I) (J : Finset (Fin n)) : ℚ :=
  𝔼 a, if A a ∧ D i a ⊆ J then (1 : ℚ) else 0

def enough (k S : ℕ) (a : Ω) : Prop :=
  A a ∧ S ≤ ∑ i, min (D i a).card k

omit [Fintype I] in
theorem retained_mean {e : ℚ} (hr : r ≤ n)
    (one : ∀ i (J : Finset (Fin n)), J.card = r → hitMass A D i J ≤ e) (i : I) :
    (𝔼 a, if A a then rho n r (D i a).card else 0) ≤ e := by
  let Js := (univ : Finset (Fin n)).powersetCard r
  have ne : Js.Nonempty := by
    rw [← card_pos, show Js = univ.powersetCard r from rfl,
        card_powersetCard, card_univ, Fintype.card_fin]
    exact Nat.choose_pos hr
  calc
    _ = 𝔼 a, 𝔼 J ∈ Js, if A a ∧ D i a ⊆ J then (1 : ℚ) else 0 := by
      apply expect_congr rfl
      intro a _
      by_cases ha : A a
      · simp only [ha, true_and, ite_true]
        exact (retain_prob hr (D i a)).symm
      · simp [ha]
    _ ≤ e := by
      rw [expect_comm]
      exact expect_le ne fun J hj => one i J (mem_powersetCard.mp hj).2

theorem covered [Nonempty I] {e a : ℚ}
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k)
    (mass : a ≤ 𝔼 w, if A w then (1:ℚ) else 0)
    (one : ∀ i (J : Finset (Fin n)), J.card = r → hitMass A D i J ≤ e) :
    a - e / rho n r s ≤
      𝔼 w, if enough A D k (Fintype.card I*s) w then (1:ℚ) else 0 := by
  have rn : r ≤ n := by omega
  let v (i : I) (w : Ω) := (D i w).card
  let f (i : I) (w : Ω) := rho n r (v i w)
  obtain ⟨c,hc,line⟩ := supportLine hr hs hk
  have budget : (𝔼 w, if A w then ∑ i, f i w else 0) ≤ Fintype.card I * e := by
    calc
      _ = 𝔼 w, ∑ i, if A w then f i w else 0 := by
        apply expect_congr rfl
        intro w _
        by_cases h : A w <;> simp [h]
      _ ≤ _ := by
        rw [expect_sum_comm]
        simpa only [card_univ, nsmul_eq_mul] using
          sum_le_card_nsmul (univ : Finset I)
            (fun i => 𝔼 w, if A w then f i w else 0) e
            (fun i _ => retained_mean A D rn one i)
  have h := Batched.Hyper.accepted_coverage (k := k) (s := (s:ℚ)) A v f (rho_pos rn hs)
    hc (fun _ _ _ => rho_nonneg _ _ _) (fun w _ i => line (v i w)) budget
  refine (sub_le_sub mass (le_refl _)).trans (h.trans ?_)
  apply expect_le_expect
  intro w _
  have eq : (Fintype.card I : ℚ)*s ≤ Batched.Hyper.total k v w ↔
      Fintype.card I*s ≤ ∑ i, min (D i w).card k := by
    unfold Batched.Hyper.total v
    rw [← Nat.cast_sum, ← Nat.cast_mul, Nat.cast_le]
  unfold enough
  split <;> split <;> first | exact le_rfl | exact zero_le_one | tauto

theorem root_bound {x y e : ℚ} (hsq : x^2 ≤ y) (he : 0 ≤ e) (hb : y ≤ e^2) :
    x ≤ e := by
  by_contra! h
  exact (not_lt_of_ge (hsq.trans hb)) (pow_lt_pow_left₀ h he (by decide : 2 ≠ 0))

end
end R6
