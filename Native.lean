import Communication
import RS
import Clean
import Mass
import BitsFixed

/-! Specialization to a linear RS head, 16 base-field words per band.
The finite model fixes the read budget and includes a public, independent tape. -/
namespace R6
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev Rows (K k : ℕ) (F : Type) := Fin K → Fin 16 → Fin k → F
variable {K n k V L p : ℕ} {T Z F : Type} [Field F]
variable (α : Fin n → F) (inj : Function.Injective α)

def code (K k : ℕ) (α : Fin n → F) (inj : Function.Injective α) :
    BandCode (Rows K k F) (Fin 16 → F) K n k where
  enc := rsBand α
  add := rsBand_add α
  onto := fun D h => rsBand_onto α inj D h

abbrev Standard (T Z : Type) (α : Fin n → F) (inj : Function.Injective α)
    (K k V L : ℕ) := Run T Z (code K k α inj) V L

def cost (K L V p S : ℕ) : ℚ :=
  (2:ℚ)^(814*K+L+1) * (V.choose S:ℚ) * (K:ℚ)^S * (1 / (p:ℚ)^(16*S))

variable [Fintype F] [Fintype T] [Nonempty T]
variable {α : Fin n → F} {inj : Function.Injective α}

/-- All admissibility costs except the single retained-set experiment. -/
structure Honest (d : Standard T Z α inj K k V L) (p : ℕ) (δ : ℚ) where
  size : Fintype.card F = p
  complete : 1-δ ≤ 𝔼 a, if d.accept a then (1:ℚ) else 0
  clean : CleanBudget d.separated K n p

theorem main_count [NeZero K] (d : Standard T Z α inj K k V L)
    {δ e : ℚ} {r s : ℕ} (h : Honest d p δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k)
    (tests : ∀ i (J : Finset (Fin n)), J.card = r → hitMass d.good d.access i J ≤ e) :
    (1-δ-delta K n p) - e / rho n r s ≤ cost K L V p (4*K*s) := by
  have H := d.combine hr hs hk h.complete h.clean.bound tests
  have E : Fintype.card (Fin 16 → F) = p^16 := by
    rw [Fintype.card_fun, h.size, Fintype.card_fin]
  rw [E, Nat.cast_pow, ← pow_mul] at H
  exact H

/-- From a single-view simulation for every retained set to the snapshot inequality. -/
theorem snapshot_count [NeZero K] (d : Standard T Z α inj K k V L)
    {δ ε : ℚ} {r s threshold : ℕ} (h : Honest d p δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k) (ht : r < threshold)
    (tests : ∀ i (J : Finset (Fin n)), J.card = r →
      SnapshotTest (hitMass d.good d.access i J) ε r threshold) :
    (1-δ-delta K n p) - ε / rho n r s ≤ cost K L V p (4*K*s) :=
  main_count d h hr hs hk (fun i J hj => (tests i J hj).bound ht)

/-- The binding arm has two independent tapes after conditioning on shared data. -/
theorem binding_count [NeZero K] (d : Standard T Z α inj K k V L)
    {δ ε e : ℚ} {r s : ℕ} (h : Honest d p δ)
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k)
    (he : 0 ≤ e) (sq : ε + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 ≤ e^2)
    (tests : ∀ i (J : Finset (Fin n)), J.card = r →
      BindingTest (hitMass d.good d.access i J) ε (1/(p:ℚ)^20) (20/(p:ℚ)^6)) :
    (1-δ-delta K n p) - e / rho n r s ≤ cost K L V p (4*K*s) :=
  main_count d h hr hs hk (fun i J hj => root_bound (tests i J hj).bound he sq)

end
end R6
