import Replay
import Stages
import SelectLabels
import Mathlib.Algebra.BigOperators.Fin

/-! One fixed public table, one fixed public input / proof candidate.
No restriction on how the verifier obtained its (padded) sequence of reads. -/
namespace R6
open Finset
open scoped Classical BigOperators
noncomputable section
variable {X B Z : Type} {K n k V S : ℕ}

structure BandCode (X B : Type) (K n k : ℕ) [AddCommGroup X] [AddCommGroup B] where
  enc : X → Coord K n → B
  add : ∀ x y c, enc (x + y) c = enc x c + enc y c
  onto : ∀ D : Finset (Coord K n), cap k D →
    ∀ y : ↥D → B, ∃ z, ∀ c : ↥D, enc z c = y c

abbrev Four (X : Type) := X × X × X × X

structure Table (Z B : Type) (n : ℕ) where
  start : Fin n → Z
  step : Z → B → Z

variable [AddCommGroup X] [AddCommGroup B] [Fintype X] [Fintype B]
variable (C : BandCode X B K n k) (t : Table Z B n)

def payload (a : Four X) (b : Fin 4) : Coord K n → B :=
  match b with
  | 0 => C.enc a.1
  | 1 => C.enc a.2.1
  | 2 => C.enc a.2.2.1
  | 3 => C.enc a.2.2.2

def enter0 (t : Table Z B n) (c : Coord K n) : Z := t.start c.2
def enter1 (x : X) (c : Coord K n) : Z := t.step (enter0 t c) (C.enc x c)
def enter2 (x y : X) (c : Coord K n) : Z := t.step (enter1 C t x c) (C.enc y c)
def enter3 (x y z : X) (c : Coord K n) : Z := t.step (enter2 C t x y c) (C.enc z c)

def incoming (a : Four X) (b : Fin 4) : Coord K n → Z :=
  match b with
  | 0 => enter0 t
  | 1 => enter1 C t a.1
  | 2 => enter2 C t a.1 a.2.1
  | 3 => enter3 C t a.1 a.2.1 a.2.2.1

theorem local_count (r : Reads V Z B) (w : Pick K V S) (b : Fin 4)
    (st : Coord K n → Z) :
    (𝔼 x, if checkBand k r w b st (C.enc x) then (1:ℚ) else 0) *
      (Fintype.card B : ℚ)^(assigned r w b st).card ≤ 1 := by
  let D := assigned r w b st
  by_cases hc : cap k D
  · let f (c : Coord K n) : B := if h : ∃ u, stateHit r w b st c u then
        (r h.choose.val).2 else 0
    have h := bandFiber D f C.enc (bandShift D f C.enc C.add (C.onto _ hc))
    refine le_trans ?_ h
    apply mul_le_mul_of_nonneg_right _ (pow_nonneg (Nat.cast_nonneg _) _)
    apply expect_le_expect
    intro x _
    by_cases ok : checkBand k r w b st (C.enc x)
    · have all : ∀ c ∈ D, C.enc x c = f c := by
        intro c hin
        have hu : ∃ u, stateHit r w b st c u := (mem_filter.mp hin).2
        simp only [f, dite_eq_left hu]
        exact ok.2 _ _ hu.choose_spec
      rw [ite_eq_left all, ite_eq_left ok]
    · simp only [ok, ite_false]
      split <;> simp
  · have no (x : X) : ¬checkBand k r w b st (C.enc x) := fun h => hc h.1
    simp [no]

def certified (r : Reads V Z B) (w : Pick K V S) (a : Four X) : Prop :=
  (∀ b, checkBand k r w b (incoming C t a b) (payload C a b)) ∧
  (∑ b, (assigned r w b (incoming C t a b)).card) = S

theorem certified_count (r : Reads V Z B) (w : Pick K V S) :
    (𝔼 a : Four X, if certified C t r w a then (1 : ℚ) else 0) ≤
       1 / (Fintype.card B : ℚ)^S := by
  have one : (1:ℚ) ≤ Fintype.card B := Nat.one_le_cast.mpr Fintype.card_pos
  rw [← univ_product_univ, expect_product]
  simp_rw [show (univ : Finset (X × X × X)) = univ ×ˢ univ from univ_product_univ.symm,
    expect_product, show (univ : Finset (X × X)) = univ ×ˢ univ from univ_product_univ.symm,
    expect_product]
  refine fourBands
    (assigned r w 0 (enter0 t)).card
    (fun x => (assigned r w 1 (enter1 C t x)).card)
    (fun x y => (assigned r w 2 (enter2 C t x y)).card)
    (fun x y z => (assigned r w 3 (enter3 C t x y z)).card)
    (fun x => checkBand k r w 0 (enter0 t) (C.enc x))
    (fun x y => checkBand k r w 1 (enter1 C t x) (C.enc y))
    (fun x y z => checkBand k r w 2 (enter2 C t x y) (C.enc z))
    (fun x y z a => checkBand k r w 3 (enter3 C t x y z) (C.enc a))
    (fun x y z a => certified C t r w (x,y,z,a)) one
    (local_count C _ _ _ _) (fun _ => local_count C _ _ _ _)
    (fun _ _ => local_count C _ _ _ _) (fun _ _ _ => local_count C _ _ _ _) ?_
  rintro x y z a ⟨ok,sz⟩
  refine ⟨ok 0,ok 1,ok 2,ok 3,?_⟩
  simp only [Fin.sum_univ_succ, Finset.univ_eq_empty, sum_empty, add_zero, ← add_assoc] at sz
  exact sz

def visited (r : Reads V Z B) (a : Four X) :=
  labels r (incoming C t a) (payload C a)

omit [Fintype X] [Fintype B] in
theorem witness (r : Reads V Z B) (a : Four X)
    (hg : Separated (incoming C t a) (payload C a))
    (many : S ≤ ∑ i, min (visited C t r a i).card k) :
    ∃ w : Pick K V S, certified C t r w a := by
  obtain ⟨A,sz,used,small⟩ := selectLabels _ many
  obtain ⟨w,ok,he⟩ := recover r _ _ hg A sz used small
  refine ⟨w,ok,?_⟩
  simp only [he]
  exact (sliceSum A).trans sz

end
end R6
