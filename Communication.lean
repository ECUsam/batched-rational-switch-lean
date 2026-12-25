import Forest
import Marginal

/-! Communication with fixed public/coin tape. The record is a bounded alphabet:
one ordered public input and one variable-length prover script. Padding query slots
never count as genuine accesses. -/
namespace R6
open Finset
open scoped BigOperators Classical
noncomputable section

abbrev Header (K L : ℕ) := Fin (2^(814*K+L+1))
abbrev Sample (T X : Type) := T × Four X
abbrev Block (K : ℕ) := Fin 4 × Fin K

variable {X B Z T : Type} {K n k V L S : ℕ}
variable [AddCommGroup X] [AddCommGroup B]

/-- The public functions, external points and tapes are drawn independently
of the four message bands. Reads may be arbitrary functions of tape and record. -/
structure Run (T Z : Type) (C : BandCode X B K n k) (V L : ℕ) where
  table : T → Table Z B n
  record : Sample T X → Header K L
  replay : T → Header K L → Reads V Z B
  used : T → Header K L → Finset (Fin V)
  accept : Sample T X → Prop
  regular : Sample T X → Prop

variable {C : BandCode X B K n k}
namespace Run
variable (d : Run T Z C V L)

/-- The full honest prefix, including setup, wrappers and internal nodes, may
impose additional checks beyond the leaf-level separation used in recovery. -/
def separated (a : Sample T X) := d.regular a ∧
  Separated (incoming C (d.table a.1) a.2) (payload C a.2)
def good (a : Sample T X) := d.accept a ∧ d.separated a

def access (i : Block K) (a : Sample T X) : Finset (Fin n) :=
  univ.filter fun j => ∃ u ∈ d.used a.1 (d.record a),
    d.replay a.1 (d.record a) u = (incoming C (d.table a.1) a.2 i.1 (i.2,j),
      payload C a.2 i.1 (i.2,j))

def contained (i : Block K) (J : Finset (Fin n)) (a : Sample T X) :=
  d.good a ∧ d.access i a ⊆ J

theorem pick_evidence {a : Sample T X} (h : enough d.good d.access k S a) :
    ∃ u : Header K L × Pick K V S,
      certified C (d.table a.1) (d.replay a.1 u.1) u.2 a.2 := by
  have count : S ≤ ∑ i, min (visited C (d.table a.1) (d.replay a.1 (d.record a)) a.2 i).card k := by
    apply h.2.trans
    apply sum_le_sum
    intro i _
    apply min_le_min _ le_rfl
    apply card_le_card
    intro j hj
    obtain ⟨u,_,hu⟩ := (mem_filter.mp hj).2
    exact mem_filter.mpr ⟨mem_univ _,u,hu⟩
  obtain ⟨w,hw⟩ := witness _ _ _ _ h.1.2.2 count
  exact ⟨(d.record a,w),hw⟩

variable [Fintype T] [Fintype X] [Fintype B] [Nonempty T]

theorem union_average {A W : Type} [Fintype A] [Fintype W]
    (P : A → Prop) (E : W → A → Prop) {u : ℚ}
    (sub : ∀ a, P a → ∃ w, E w a)
    (single : ∀ w, (𝔼 a, if E w a then (1:ℚ) else 0) ≤ u) :
    (𝔼 a, if P a then (1:ℚ) else 0) ≤ (Fintype.card W : ℚ)*u := by
  calc
    _ ≤ 𝔼 a, ∑ w, if E w a then (1:ℚ) else 0 := by
      apply expect_le_expect
      intro a _
      rw [sum_boole]
      split
      · next h =>
        obtain ⟨w,hw⟩ := sub a h
        exact Nat.one_le_cast.mpr (card_pos.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,hw⟩⟩)
      · exact Nat.cast_nonneg _
    _ ≤ _ := by
      rw [expect_sum_comm]
      simpa only [card_univ, nsmul_eq_mul] using
        sum_le_card_nsmul univ (fun w => 𝔼 a, if E w a then (1:ℚ) else 0) u
          (fun w _ => single w)

/-- Strengthened replay count. No independence of the different verifier
queries, of different roots' visit sets, or of successful transcripts. -/
theorem communication (S : ℕ) :
    (𝔼 a, if enough d.good d.access k S a then (1:ℚ) else 0) ≤
    (2:ℚ)^(814*K+L+1) * (V.choose S:ℚ) * (K:ℚ)^S * (1 / (Fintype.card B:ℚ)^S) := by
  let E (u : Header K L × Pick K V S) (a : Sample T X) :=
    certified C (d.table a.1) (d.replay a.1 u.1) u.2 a.2
  have single (u : Header K L × Pick K V S) :
      (𝔼 a, if E u a then (1:ℚ) else 0) ≤ 1 / (Fintype.card B:ℚ)^S := by
    rw [← univ_product_univ, expect_product]
    apply expect_le univ_nonempty
    intro t _
    exact certified_count C (d.table t) (d.replay t u.1) u.2
  have main := union_average _ E (fun _ h => d.pick_evidence h) single
  rw [Fintype.card_prod, pick_count, Fintype.card_fin] at main
  simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← mul_assoc] using main

omit [Fintype B] [Nonempty T] in
theorem good_mass {δ Δ : ℚ}
    (complete : 1-δ ≤ 𝔼 a, if d.accept a then (1:ℚ) else 0)
    (bad : (𝔼 a, if ¬d.separated a then (1:ℚ) else 0) ≤ Δ) :
    1-δ-Δ ≤ 𝔼 a, if d.good a then (1:ℚ) else 0 := by
  refine (sub_le_sub complete bad).trans ?_
  rw [← expect_sub_distrib]
  apply expect_le_expect
  intro a _
  by_cases h : d.accept a <;> by_cases g : d.separated a <;> simp [good,h,g]

theorem combine [NeZero K] {s r : ℕ} {δ Δ e : ℚ}
    (hr : 2*r ≤ n) (hs : s ≤ r) (hk : s+2 ≤ k)
    (complete : 1-δ ≤ 𝔼 a, if d.accept a then (1:ℚ) else 0)
    (bad : (𝔼 a, if ¬d.separated a then (1:ℚ) else 0) ≤ Δ)
    (tests : ∀ i (J : Finset (Fin n)), J.card = r → hitMass d.good d.access i J ≤ e) :
    (1-δ-Δ) - e / rho n r s ≤
    (2:ℚ)^(814*K+L+1) * (V.choose (4*K*s):ℚ) * (K:ℚ)^(4*K*s) *
      (1 / (Fintype.card B:ℚ)^(4*K*s)) := by
  have h := covered d.good d.access hr hs hk (d.good_mass complete bad) tests
  rw [show Fintype.card (Block K) = 4*K by simp [Block]] at h
  exact h.trans (d.communication _)

end Run
end
end R6
