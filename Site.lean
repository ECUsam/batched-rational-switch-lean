import ByLabel
import Bounds
import Mathlib.Tactic.FinCases
namespace R6.R3
open Finset FrozenLog
open scoped BigOperators Classical
noncomputable section

abbrev Raw := Fin (2^512)
abbrev Key := Word × Raw
abbrev Hash := Key → Word
abbrev Msg (F : Type) (K k : ℕ) := Four (Rows K k F)
abbrev Pt (E : Type) := Fin 20 → E
abbrev Tape (R E : Type) := (R × Pt E) × Hash
abbrev World (R E F : Type) (K k : ℕ) := NativeSample (Tape R E) F K k

structure Shape (F : Type) (n : ℕ) where
  α : Fin n → F
  inj : Function.Injective α
  setup : Key
  mask : Word → Fin n → Word
  pack : (Fin 16 → F) ↪ Raw

variable {F : Type} [Field F] {n K k : ℕ}
namespace Shape
variable (d : Shape F n) (x : Msg F K k)

def table (a : Hash) : Table Word (Fin 16 → F) n :=
  ⟨d.mask (a d.setup),fun z v => a (z,d.pack v)⟩

def addr (a : Hash) (b : Fin 4) (c : Coord K n) : Key :=
  (incoming (code K k d.α d.inj) (d.table a) x b c,
   d.pack (payload (code K k d.α d.inj) x b c))

theorem addr_inj {a : Hash}
    (h : Separated (incoming (code K k d.α d.inj) (d.table a) x)
      (payload (code K k d.α d.inj) x)) :
    Function.Injective (fun l : Label K n => d.addr x a l.1 l.2) := by
  intro i j eq
  apply h.distinct
  exact Prod.ext (congrArg (fun z : Key => z.1) eq) (d.pack.injective (congrArg (fun z : Key => z.2) eq))

def prior (i : Block K) (a : Hash) (q : Key) : Prop :=
  q = d.setup ∨ ∃ b : Fin 4, b < i.1 ∧ ∃ j, q = d.addr x a b (i.2,j)

theorem addr_stable (i : Block K) (a b : Hash)
    (same : ∀ q, d.prior x i a q → b q = a q)
    (l : Fin 4) (hl : l ≤ i.1) (j : Fin n) :
    d.addr x b l (i.2,j) = d.addr x a l (i.2,j) := by
  have h := same d.setup (Or.inl rfl)
  have h0 : d.addr x b 0 (i.2,j) = d.addr x a 0 (i.2,j) := by
    simp only [addr,incoming,enter0,table,h]
  have step (m : Fin 4) (hm : m < i.1) (eq : d.addr x b m (i.2,j) = d.addr x a m (i.2,j)) :
      b (d.addr x b m (i.2,j)) = a (d.addr x a m (i.2,j)) := by
    rw [eq]
    exact same _ (Or.inr ⟨m,hm,j,rfl⟩)
  have h1 (hx : 1 ≤ i.1) : d.addr x b 1 (i.2,j) = d.addr x a 1 (i.2,j) :=
    Prod.ext (step 0 (by omega) h0) rfl
  have h2 (hx : 2 ≤ i.1) : d.addr x b 2 (i.2,j) = d.addr x a 2 (i.2,j) :=
    Prod.ext (step 1 (by omega) (h1 (by omega))) rfl
  fin_cases l
  · exact h0
  · exact h1 hl
  · exact h2 hl
  · change (3 : Fin 4) ≤ i.1 at hl
    exact Prod.ext (step 2 (by omega) (h2 (by omega))) rfl

def schedule (i : Block K) : Schedule Key Word n where
  site a j := d.addr x a i.1 (i.2,j)
  prior := d.prior x i
  stable := by
    intro a b same
    have key := d.addr_stable x i a b same
    refine ⟨funext (key i.1 le_rfl),?_⟩
    funext q
    apply propext
    unfold prior
    refine or_congr Iff.rfl ⟨?_,?_⟩
    · rintro ⟨l,hl,j,hj⟩
      exact ⟨l,hl,j,hj.trans (key l hl.le j)⟩
    · rintro ⟨l,hl,j,hj⟩
      exact ⟨l,hl,j,hj.trans (key l hl.le j).symm⟩

theorem isReady (i : Block K) (J : Finset (Fin n)) (a : Hash)
    (distinct : Function.Injective (fun l : Label K n => d.addr x a l.1 l.2))
    (off : ∀ b c, d.addr x a b c ≠ d.setup) :
    (d.schedule x i).ready J a := by
  constructor
  · intro j l eq
    exact congrArg (fun z : Label K n => z.2.2)
      (distinct (a₁ := (i.1,i.2,j)) (a₂ := (i.1,i.2,l)) eq)
  · intro j _
    rintro (hs|⟨l,hl,u,eq⟩)
    · exact off _ _ hs
    · have he : (i.1,i.2,j) = (l,i.2,u) := distinct eq
      exact hl.ne (congrArg Prod.fst he).symm

end Shape
end
end R6.R3
