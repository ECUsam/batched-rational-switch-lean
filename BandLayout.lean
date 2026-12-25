import UniformArm
import Native
import AnchorSample
import Mathlib.Tactic.FinCases

/-! Remove one of the four bands of one root. No extra copy of the unknown
band is present in the common part of the message layout. -/

namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

abbrev Full (F : Type) (K k : ℕ) := Four (Rows K k F)
abbrev Rest (F : Type) (K k : ℕ) (i : Block K) :=
  {j : Block K // j ≠ i} → OneBand F k

variable {F E : Type} {K k n p : ℕ}

def bandAt (a : Full F K k) (i : Block K) : OneBand F k :=
  match i.1 with
  | 0 => a.1 i.2
  | 1 => a.2.1 i.2
  | 2 => a.2.2.1 i.2
  | 3 => a.2.2.2 i.2

def allBands (F : Type) (K k : ℕ) : Full F K k ≃ (Block K → OneBand F k) where
  toFun := bandAt
  invFun f := (fun i => f (0,i), fun i => f (1,i), fun i => f (2,i), fun i => f (3,i))
  left_inv _ := rfl
  right_inv f := by
    funext ⟨b,i⟩
    fin_cases b <;> rfl

def takeOne (F : Type) (k : ℕ) {K : ℕ} (i : Block K) :
    (Block K → OneBand F k) ≃ Rest F K k i × OneBand F k where
  toFun f := (fun j => f j.val, f i)
  invFun zx j := if h : j = i then zx.2 else zx.1 ⟨j,h⟩
  left_inv f := by
    funext j
    by_cases e : j = i <;> simp [e]
  right_inv zx := by
    apply Prod.ext
    · funext j
      simp [j.property]
    · simp

def splitBand (F : Type) (k : ℕ) {K : ℕ} (i : Block K) :
    Full F K k ≃ Rest F K k i × OneBand F k :=
  (allBands F K k).trans (takeOne F k i)

theorem split_here (i : Block K) (z : Rest F K k i) (x : OneBand F k) :
    bandAt ((splitBand F k i).symm (z,x)) i = x :=
  congrArg Prod.snd ((splitBand F k i).apply_symm_apply (z,x))

theorem split_other (i : Block K) (z : Rest F K k i) (x : OneBand F k)
    (j : Block K) (h : j ≠ i) :
    bandAt ((splitBand F k i).symm (z,x)) j = z ⟨j,h⟩ :=
  congrArg (fun e => e.1 ⟨j,h⟩) ((splitBand F k i).apply_symm_apply (z,x))

theorem split_average [Fintype F] (i : Block K) (h : Full F K k → ℚ) :
    (𝔼 a, h a) = 𝔼 z, 𝔼 x, h ((splitBand F k i).symm (z,x)) := by
  have e := Fintype.expect_equiv (splitBand F k i).symm
    (fun zx => h ((splitBand F k i).symm zx)) h (fun _ => rfl)
  rw [← e, ← univ_product_univ, expect_product]

variable [Field F]
def evalBand (α : Fin n → F) (x : OneBand F k) (j : Fin n) : Fin 16 → F :=
  fun b => ∑ m : Fin k, x b m * α j ^ m.val

theorem payload_band (α : Fin n → F) (inj : Function.Injective α)
    (a : Full F K k) (i : Block K) (j : Fin n) :
    payload (code K k α inj) a i.1 (i.2,j) = evalBand α (bandAt a i) j := by
  obtain ⟨b,l⟩ := i
  fin_cases b <;> rfl

def projection (α : Fin n → F) (J : Finset (Fin n)) :
    OneBand F k →+ (↥J → Fin 16 → F) where
  toFun x j := evalBand α x j.val
  map_zero' := by
    funext j b
    simp [evalBand]
  map_add' x y := by
    funext j b
    simp [evalBand,add_mul,sum_add_distrib]

theorem bandArm [Fintype F] [Field E] [Fintype E] (α : Fin n → F) (J : Finset (Fin n))
    (g : (projection (k := k) α J).range → OneBand F k →+ (Fin 12 → F))
    (G : OneBand F k → (Fin 20 → E) → Prop) (enc : OneBand F k → (Fin 20 → Bool) → E)
    (inj : Function.Injective enc) (hf : Fintype.card F = p)
    (gap : J.card+2 = k) (he : Fintype.card E = p^6) :
    (𝔼 x, 𝔼 u, armFlag (G x u))^2 ≤
    (𝔼 x, 𝔼 y ∈ classOf (obs (projection α J) g) x, 𝔼 u, armFlag (conflict G enc x y u))
      + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  refine uniformArm _ g G enc inj (hf ▸ Fintype.card_pos) gap ?_ ?_ he
  · simp only [Nat.card_eq_fintype_card, OneBand, Fintype.card_fun, Fintype.card_fin, hf]
    rw [← pow_mul, Nat.mul_comm]
  · simp only [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      Fintype.card_coe, hf, ← pow_mul, pow_add, le_refl]

end
end R6.R3
