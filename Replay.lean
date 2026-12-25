import Hyper
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-! A short transcript is replayed after the public oracles and all coins are fixed.
The decoder sees only incoming states and chosen query positions. -/
namespace R6
open Finset
open scoped Classical
noncomputable section

abbrev Coord (K n : ℕ) := Fin K × Fin n
abbrev Label (K n : ℕ) := Fin 4 × Coord K n
abbrev Pick (K V S : ℕ) :=
  Σ u : ↥((univ : Finset (Fin V)).powersetCard S), ↥u.val → Fin K
variable {K n V S k : ℕ} {Z B : Type}

theorem pick_count :
    Fintype.card (Pick K V S) = V.choose S * K^S := by
  unfold Pick
  rw [Fintype.card_sigma]
  have eq : ∀ u : ↥((univ : Finset (Fin V)).powersetCard S),
      Fintype.card (↥u.val → Fin K) = K^S := by
    intro u
    rw [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe,
      (mem_powersetCard.mp u.property).2]
  simp only [eq, sum_const, card_univ, Fintype.card_coe, card_powersetCard,
    Fintype.card_fin, smul_eq_mul]

abbrev Reads (V : ℕ) (Z B : Type) := Fin V → Z × B

def labels (r : Reads V Z B) (st : Fin 4 → Coord K n → Z)
    (v : Fin 4 → Coord K n → B) (i : Fin 4 × Fin K) : Finset (Fin n) :=
  univ.filter fun j => ∃ u, r u = (st i.1 (i.2,j), v i.1 (i.2,j))

/-- On a separated tree, first states may be shared across roots,
but every later incoming state names exactly one label. -/
structure Separated (st : Fin 4 → Coord K n → Z)
    (v : Fin 4 → Coord K n → B) : Prop where
  distinct : Function.Injective (fun a : Label K n => (st a.1 a.2, v a.1 a.2))
  identifies : ∀ b c b' c', st b c = st b' c' →
    (b = 0 → c.1 = c'.1) → (b,c) = (b',c')

def stateHit (r : Reads V Z B) (w : Pick K V S) (b : Fin 4) (st : Coord K n → Z)
    (c : Coord K n) (u : ↥w.1.val) : Prop :=
  st c = (r u.val).1 ∧ (b = 0 → c.1 = w.2 u)

def assigned (r : Reads V Z B) (w : Pick K V S) (b : Fin 4) (st : Coord K n → Z) :
    Finset (Coord K n) :=
  univ.filter fun c => ∃ u, stateHit r w b st c u

def cap (k : ℕ) (D : Finset (Coord K n)) : Prop :=
  ∀ i, ((univ : Finset (Fin n)).filter (fun j => (i,j) ∈ D)).card ≤ k

def checkBand (k : ℕ) (r : Reads V Z B) (w : Pick K V S) (b : Fin 4)
    (st : Coord K n → Z) (v : Coord K n → B) : Prop :=
  cap k (assigned r w b st) ∧ ∀ c u, stateHit r w b st c u → v c = (r u.val).2

/-- A subset of genuine accessed labels gives a witness with only S positions
and S root indices. Separation is used for inclusion, never for conditioning. -/
theorem recover (r : Reads V Z B) (st : Fin 4 → Coord K n → Z)
    (v : Fin 4 → Coord K n → B) (sep : Separated st v)
    (A : Finset (Label K n)) (size : A.card = S)
    (used : ∀ a ∈ A, a.2.2 ∈ labels r st v (a.1,a.2.1))
    (small : ∀ b i, ((univ : Finset (Fin n)).filter (fun j => (b,i,j) ∈ A)).card ≤ k) :
    ∃ w : Pick K V S, (∀ b, checkBand k r w b (st b) (v b)) ∧
      ∀ b, assigned r w b (st b) = univ.filter (fun c => (b,c) ∈ A) := by
  have hit : ∀ a : ↥A, ∃ u, r u = (st a.val.1 a.val.2, v a.val.1 a.val.2) := by
    intro a
    exact (mem_filter.mp (used a a.property)).2
  choose pos correct using hit
  have hinj : Function.Injective pos := by
    intro a d eq
    exact Subtype.ext (sep.distinct ((correct a).symm.trans
      ((congrArg r eq).trans (correct d))))
  let U := univ.image pos
  have cardU : U.card = S := by
    rw [show U = univ.image pos from rfl, card_image_of_injective _ hinj,
        card_univ, Fintype.card_coe, size]
  have inv : ∀ u : ↥U, ∃ a, pos a = u.val := by
    intro u
    obtain ⟨a,_,ha⟩ := mem_image.mp u.property
    exact ⟨a,ha⟩
  choose src back using inv
  let w : Pick K V S := ⟨⟨U,mem_powersetCard.mpr ⟨subset_univ _,cardU⟩⟩,
    fun u => (src u).val.2.1⟩
  have read (u : ↥U) : r u.val = (st (src u).val.1 (src u).val.2,
      v (src u).val.1 (src u).val.2) := (congrArg r (back u).symm).trans (correct _)
  have unique (b : Fin 4) (c : Coord K n) (u : ↥U)
      (h : stateHit r w b (st b) c u) : (b,c) = (src u).val :=
    sep.identifies _ _ _ _ (h.1.trans (congrArg Prod.fst (read u))) h.2
  have eqn (b : Fin 4) : assigned r w b (st b) = univ.filter (fun c => (b,c) ∈ A) := by
    ext c
    simp only [assigned, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨u,h⟩
      rw [unique b c u h]
      exact (src u).property
    · intro hc
      let a : ↥A := ⟨(b,c),hc⟩
      let u : ↥U := ⟨pos a,mem_image.mpr ⟨a,mem_univ _,rfl⟩⟩
      have hs : src u = a := hinj (back u)
      refine ⟨u, ?_, fun _ => ?_⟩
      · exact (congrArg Prod.fst (correct a)).symm
      · exact congrArg (fun z : ↥A => z.val.2.1) hs.symm
  refine ⟨w,fun b => ⟨?_,?_⟩,eqn⟩
  · intro i
    rw [eqn]
    simpa only [mem_filter, mem_univ, true_and] using small b i
  · intro c u hu
    have hv := congrArg (fun a : Label K n => v a.1 a.2) (unique b c u hu)
    exact hv.trans (congrArg Prod.snd (read u)).symm

end
end R6
