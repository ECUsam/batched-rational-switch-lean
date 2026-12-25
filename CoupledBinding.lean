import ConcreteArms

/-!
# First-read coupling for the two R6 marginal tests

A finite prefix chooses candidate coordinates adaptively. Coordinates already
read by this prefix are removed. Swapping the remaining coordinates between a
public table and independent spare randomness is an involution: it preserves
the entire prefix. Uniform marginal transport follows by reindexing finite
sums. Format-dependent layouts are explicit deterministic data below.
-/

namespace R6

open Finset ReaderTree
open scoped BigOperators Classical

noncomputable section

/-- Prefix reads are fixed once the non-table randomness and responses are fixed.
The final set can depend on all responses in the prefix. -/
inductive PreRead (K V : Type) where
  | mark (wanted : K → Prop)
  | read (k : K) (next : V → PreRead K V)

namespace PreRead

variable {K V : Type}

def fresh (a : K → V) : PreRead K V → K → Prop
  | mark wanted => wanted
  | read k next => fun j => j ≠ k ∧ fresh a (next (a k)) j

theorem stable (t : PreRead K V) (a b : K → V)
    (e : ∀ k, ¬fresh a t k → a k = b k) : fresh a t = fresh b t := by
  induction t with
  | mark => rfl
  | read k next ih =>
    have ek := e k (by simp [fresh])
    have eq := ih (a k) fun j hj => e j fun s => hj s.2
    simp only [fresh, ← ek, eq]

/-- Swap a coordinate if and only if the first-read prefix allows it. -/
def flipTables (t : PreRead K V) (a b : K → V) : (K → V) × (K → V) :=
  (localResponses a b (fresh a t), localResponses b a (fresh a t))

theorem sameFresh (t : PreRead K V) (a b : K → V) :
    fresh (flipTables t a b).1 t = fresh a t :=
  (stable t a _ fun k hk => by simp [flipTables, localResponses, hk]).symm

theorem twice (t : PreRead K V) (a b : K → V) :
    flipTables t (flipTables t a b).1 (flipTables t a b).2 = (a,b) := by
  rw [flipTables, sameFresh]
  apply Prod.ext <;> funext k <;> by_cases h : fresh a t k <;>
    simp [localResponses, flipTables, h]

variable {X L : Type}

def flipAux (t : X → PreRead K V)
    (u : (X × (K → V)) × (K → V) × L) :
    (X × (K → V)) × (K → V) × L :=
  let pair := flipTables (t u.1.1) u.1.2 u.2.1
  ((u.1.1,pair.1),pair.2,u.2.2)

def perm (t : X → PreRead K V) :
    (X × (K → V)) × (K → V) × L ≃ (X × (K → V)) × (K → V) × L :=
  have inv : Function.Involutive (flipAux (L := L) t) := by
    rintro ⟨⟨x,a⟩,b,l⟩
    simp only [flipAux, twice]
  ⟨flipAux t, flipAux t, inv, inv⟩

end PreRead

variable {Ω Ξ K V : Type}

/-- A deterministic interface between the honest and simulated layouts.
Base decomposes honest randomness into a non-table part and the public table.
Layout is the choice of coordinates for actual, private and auxiliary tapes
BEFORE applying the swap. The interfaces below require agreement of outputs
and execution trees, not a numerical equality or a probability bound. -/
structure TableCoupling (event : Ω → Prop)
    (actual ideal : Ξ → K → V) (omitKey : Ξ → K → Prop)
    (valid : Ξ → Prop) (reader : Ξ → ReaderTree K V) where
  X : Type
  L : Type
  R : Type
  [fx : Fintype X]
  [fk : Fintype K]
  [fv : Fintype V]
  [vn : Nonempty V]
  [fl : Fintype L]
  [ln : Nonempty L]
  [fr : Fintype R]
  [rn : Nonempty R]
  base : Ω ≃ X × (K → V)
  plan : X → PreRead K V
  clean : X → (K → V) → Prop
  honest : X → (K → V) → ReaderTree K V
  meaning : ∀ x a, event (base.symm (x,a)) ↔
    clean x a ∧ accepts a (honest x a) ∧ avoids a (PreRead.fresh a (plan x)) (honest x a)
  layout : (X × (K → V)) × (K → V) × L ≃ Ξ × R
  publicCoord : ∀ x a b l, actual (layout ((x,a),b,l)).1 = a
  chosen : ∀ x a b l, omitKey (layout ((x,a),b,l)).1 = PreRead.fresh a (plan x)
  idealCoord : ∀ x a b l, ideal (layout ((x,a),b,l)).1 =
    localResponses a b (PreRead.fresh a (plan x))
  cleanCoord : ∀ x a b l, valid (layout ((x,a),b,l)).1 ↔
    clean x (ideal (layout ((x,a),b,l)).1)
  readerCoord : ∀ x a b l, reader (layout ((x,a),b,l)).1 =
    honest x (ideal (layout ((x,a),b,l)).1)

attribute [instance] TableCoupling.fx TableCoupling.fl TableCoupling.ln
  TableCoupling.fr TableCoupling.rn

namespace TableCoupling

variable {event : Ω → Prop} {actual ideal : Ξ → K → V}
  {omitKey : Ξ → K → Prop} {valid : Ξ → Prop} {reader : Ξ → ReaderTree K V}
  (d : TableCoupling event actual ideal omitKey valid reader)

theorem afterSwitch (x : d.X) (a b : K → V) (l : d.L) :
    let z := (d.layout (PreRead.flipAux d.plan ((x,a),b,l))).1
    event (d.base.symm (x,a)) ↔ valid z ∧ accepts (ideal z) (reader z) ∧
      avoids (ideal z) (omitKey z) (reader z) := by
  let f := PreRead.flipTables (d.plan x) a b
  have recover : ideal (d.layout ((x,f.1),f.2,l)).1 = a := by
    rw [d.idealCoord]
    exact congrArg Prod.fst (PreRead.twice (d.plan x) a b)
  change _ ↔ valid (d.layout ((x,f.1),f.2,l)).1 ∧ _
  simp only [PreRead.flipAux, d.meaning, d.cleanCoord, d.readerCoord,
    d.chosen, PreRead.sameFresh, f] at *
  rw [recover]

include d in
theorem marginal [Fintype Ω] [Fintype Ξ] [DecidablePred event] :
    (𝔼 a, if event a then (1:ℚ) else 0) =
      𝔼 z, armFlag (valid z ∧ accepts (ideal z) (reader z) ∧
        avoids (ideal z) (omitKey z) (reader z)) := by
  let :=  d.fk
  let :=  d.fv
  let :=  d.vn
  let test (z : Ξ) := armFlag (valid z ∧ accepts (ideal z) (reader z) ∧
    avoids (ideal z) (omitKey z) (reader z))
  calc
    _ = 𝔼 v : (d.X × (K → V)), armFlag (event (d.base.symm v)) := by
      symm
      refine Fintype.expect_equiv d.base.symm _ _ ?_
      intro v
      simp [armFlag]
    _ = 𝔼 u : (d.X × (K → V)) × (K → V) × d.L, armFlag (event (d.base.symm u.1)) := by
      conv_rhs => rw [← univ_product_univ, expect_product]
      simp
    _ = 𝔼 z : Ξ × d.R, test z.1 := by
      apply Fintype.expect_equiv ((PreRead.perm d.plan).trans d.layout)
      rintro ⟨⟨x,a⟩,b,l⟩
      exact congrArg armFlag (propext (d.afterSwitch x a b l))
    _ = _ := by
      rw [← univ_product_univ, expect_product]
      simp [test]

end TableCoupling

/-- The first-snapshot game is linked to the honest retained-label event by
the first-read permutation. -/
structure CoupledSnapshot (event : Ω → Prop) (eps : ℚ) (r T : ℕ) where
  Run : Type
  [space : Fintype Run]
  [inhabited : Nonempty Run]
  Key : Type
  Answer : Type
  n : ℕ
  retained : Finset (Fin n)
  size : retained.card = r
  ideal : Run → Key → Answer
  actual : Run → Key → Answer
  deleted : Run → Key → Prop
  clean : Run → Prop
  program : Run → ReaderTree Key Answer
  bandKey : Run → Fin n → Key
  erased : ∀ w, clean w → ∀ j, j ∉ retained → deleted w (bandKey w j)
  readable : Run → Finset (Fin n)
  chain : ∀ w, clean w → ∀ j ∈ readable w, ¬deleted w (bandKey w j)
  coupling : TableCoupling event actual ideal deleted clean program
  security : (𝔼 w, armFlag (accepts (actual w) (program w) ∧ (readable w).card < T)) ≤ eps

attribute [instance] CoupledSnapshot.space CoupledSnapshot.inhabited

namespace CoupledSnapshot

variable [Fintype Ω] {event : Ω → Prop} [DecidablePred event] {eps : ℚ} {r T : ℕ}

def toTest (d : CoupledSnapshot event eps r T) :
    SnapshotTest (𝔼 a, if event a then (1 : ℚ) else 0) eps r T where
  Ω := d.Run
  Key := d.Key
  Answer := d.Answer
  n := d.n
  retained := d.retained
  size := d.size
  ideal := d.ideal
  actual := d.actual
  deleted := d.deleted
  clean := d.clean
  program := d.program
  sameReads := by
    intro w k hk
    let c := d.coupling
    obtain ⟨aux⟩ := c.rn
    obtain ⟨⟨⟨x,a⟩,b,l⟩, eq⟩ := c.layout.surjective (w,aux)
    have hw := congrArg Prod.fst eq
    change (c.layout ((x,a),b,l)).1 = w at hw
    rw [← hw, c.chosen] at hk
    rw [← hw, c.publicCoord, c.idealCoord]
    simp [localResponses,hk]
  bandKey := d.bandKey
  erased := d.erased
  readable := d.readable
  chain := d.chain
  marginal := d.coupling.marginal
  security := d.security

theorem bound (d : CoupledSnapshot event eps r T) (hr : r < T) :
    (𝔼 a, if event a then (1 : ℚ) else 0) ≤ eps := d.toTest.bound hr

end CoupledSnapshot

/-- One marginal, recoded using the shared fiber and private tape.
The coupling is applied before conditioning on the shared state. -/
structure CoupledBinding (event : Ω → Prop) (eps : ℚ) (p : ℕ) where
  H : Type
  W : Type
  Z : Type
  E : Type
  Key : Type
  Answer : Type
  [shared : Fintype H]
  [tapes : Fintype W]
  [sharedNE : Nonempty H]
  [tapesNE : Nonempty W]
  [field : Field E]
  [finite : Fintype E]
  extension : Fintype.card E = p^6
  sample : H → W → Z
  fibers : ∀ h, FiberSampling p (sample h)
  encode : Z → (Fin 20 → Bool) → E
  injective : Function.Injective encode
  actual : H → Key → Answer
  replies : H → W → Key → Answer
  designated : H → W → Key → Prop
  clean : H → W → Prop
  program : H → (Fin 20 → E) → W → ReaderTree Key Answer
  coupling : TableCoupling (Ξ := H × (Fin 20 → E) × W) event
    (fun z => actual z.1)
    (fun z => localResponses (actual z.1) (replies z.1 z.2.2) (designated z.1 z.2.2))
    (fun z => designated z.1 z.2.2) (fun z => clean z.1 z.2.2)
    (fun z => program z.1 z.2.1 z.2.2)
  security : (𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v, armFlag (accepts (actual h) (program h u w) ∧
    accepts (actual h) (program h u v) ∧
    Point.mle 20 (encode (sample h w)) u ≠ Point.mle 20 (encode (sample h v)) u)) ≤ eps

attribute [instance] CoupledBinding.shared CoupledBinding.tapes
  CoupledBinding.sharedNE CoupledBinding.tapesNE CoupledBinding.field CoupledBinding.finite

namespace CoupledBinding

variable [Fintype Ω] {event : Ω → Prop} [DecidablePred event] {eps : ℚ} {p : ℕ}

def toBinding (d : CoupledBinding event eps p) :
    ConcreteBinding (𝔼 a, if event a then (1 : ℚ) else 0) eps p where
  H := d.H
  W := d.W
  Z := d.Z
  E := d.E
  Key := d.Key
  Answer := d.Answer
  extension := d.extension
  sample := d.sample
  fibers := d.fibers
  encode := d.encode
  injective := d.injective
  actual := d.actual
  replies := d.replies
  designated := d.designated
  clean := d.clean
  program := d.program
  marginal := by
    rw [d.coupling.marginal, ← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro h _
    rw [← univ_product_univ, expect_product]
  security := d.security

theorem bound (d : CoupledBinding event eps p) :
    (𝔼 a, if event a then (1 : ℚ) else 0)^2 ≤
      eps + 1 / (p : ℚ)^20 + 20 / (p : ℚ)^6 := d.toBinding.bound

end CoupledBinding

end
end R6