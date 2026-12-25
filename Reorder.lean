import BandLayout
import Site

/-!
# Rearranging the finite executions

The bijection preserves all five independent tape coordinates, including
the spare leaf responses. Splitting out a single band still leaves the
point as the last independent coordinate.
-/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {R E F : Type} {K k n : ℕ}

def tapeEquiv (R E F : Type) (K k n : ℕ) :
    (World R E F K k × (Fin n → Word)) ≃
    ((R × Hash × (Fin n → Word)) × (Msg F K k × Pt E)) where
  toFun s := ((s.1.1.1.1,s.1.1.2,s.2),s.1.2,s.1.1.1.2)
  invFun t := ((((t.1.1,t.2.2),t.1.2.1),t.2.1),t.1.2.2)
  left_inv _ := rfl
  right_inv _ := rfl

private theorem pairMean {A B : Type} [Fintype A] [Fintype B] (g : A × B → ℚ) :
    (𝔼 s, g s) = 𝔼 a, 𝔼 b, g (a,b) := by
  rw [← univ_product_univ,expect_product]

set_option synthInstance.maxSize 512
variable [Fintype R] [Fintype E] [Fintype F]

theorem reorderTapes (f : R → Hash → (Fin n → Word) → Msg F K k → Pt E → ℚ) :
    (𝔼 w : World R E F K k, 𝔼 h, f w.1.1.1 w.1.2 h w.2 w.1.1.2) =
    (𝔼 v : R × Hash × (Fin n → Word), 𝔼 m, 𝔼 u, f v.1 v.2.1 v.2.2 m u) := by
  have eq := Fintype.expect_equiv (tapeEquiv R E F K k n)
    (fun s => f s.1.1.1.1 s.1.1.2 s.2 s.1.2 s.1.1.1.2)
    (fun t => f t.1.1 t.1.2.1 t.1.2.2 t.2.1 t.2.2) (fun _ => rfl)
  rw [pairMean, pairMean (A := R × Hash × (Fin n → Word))] at eq
  rw [eq]
  apply expect_congr rfl
  intro v _
  exact pairMean (fun t => f v.1 v.2.1 v.2.2 t.1 t.2)

theorem reorderBand (i : Block K)
    (f : R → Hash → (Fin n → Word) → Msg F K k → Pt E → ℚ) :
    (𝔼 w : World R E F K k, 𝔼 h, f w.1.1.1 w.1.2 h w.2 w.1.1.2) =
    (𝔼 v : (R × Hash × (Fin n → Word)) × Rest F K k i, 𝔼 x, 𝔼 u,
      f v.1.1 v.1.2.1 v.1.2.2 ((splitBand F k i).symm (v.2,x)) u) := by
  rw [reorderTapes, pairMean (A := R × Hash × (Fin n → Word)) (B := Rest F K k i)]
  apply expect_congr rfl
  intro v _
  exact split_average i (fun m => 𝔼 u, f v.1 v.2.1 v.2.2 m u)

end
end R6.R3
