import OraclePrefix

/-! Disjoint R3 layer starts and single-use chain states. -/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {R Key : Type} {N A : ℕ}

inductive Addr (N A : ℕ)
  | initial
  | layer (a : Fin A)
  | linked (j : Fin N)

/-- The live log is downward closed. A layer index maps to a setup call
and a reversible mask. Across one layer, distinct indices use different masks. -/
structure Layers (N A : ℕ) where
  active : Fin N → Prop
  downward : ∀ i, active i → ∀ j < i, active j
  iv : Word
  origin : Fin A → Fin N
  mask : Fin A → (Word ≃ Word)
  apart : ∀ a b, origin a = origin b → ∀ x, mask a x = mask b x → a = b
  capacity : (Fintype.card {i // active i}) + (A+1)*(A+1) ≤ N

namespace Layers
variable (g : Layers N A)

abbrev Notice (g : Layers N A) :=
  {i // g.active i} ⊕ (Option (Fin A) × Option (Fin A))

def number : g.Notice ↪ Fin N := by
  apply Classical.choice
  apply Function.Embedding.nonempty_of_card_le
  simp only [Notice,Fintype.card_sum,Fintype.card_prod,Fintype.card_option,Fintype.card_fin]
  exact g.capacity

def earlier (a : Addr N A) (ready : Fin N → Prop) :=
  match a with
  | .initial => True
  | .layer j => ready (g.origin j)
  | .linked i => ready i ∧ ∀ j, g.origin j < i ∧ ready (g.origin j)

def atState (v : Fin N → Word) : Addr N A → Word
  | .initial => g.iv
  | .layer j => g.mask j (v (g.origin j))
  | .linked i => v i

def inverseMask : Option (Fin A) → Word → Word
  | none => id
  | some j => (g.mask j).symm

def baseValue (v : Fin N → Word) : Option (Fin A) → Word
  | none => g.iv
  | some j => g.mask j (v (g.origin j))

def comparison (v : Fin N → Word) : g.Notice → Word
  | .inl i => v i.val
  | .inr (a,b) => g.inverseMask a (g.baseValue v b)

def old (v : Fin N → Word) (i j : Fin N) := if j < i then v j else g.iv

def target (i j : Fin N) (v : Fin N → Word) : Word :=
  Function.extend g.number (g.comparison (g.old v i)) (fun _ => g.iv) j

theorem target_eq (i : Fin N) (u : g.Notice) (v : Fin N → Word) :
    g.target i (g.number u) v = g.comparison (g.old v i) u :=
  g.number.injective.extend_apply _ _ _

def Clear (v : Fin N → Word) (i : Fin N) :=
  ∀ j, v i ≠ g.target i j v

theorem neq_prev {v : Fin N → Word} {i l : Fin N} (h : g.Clear v i)
    (hl : g.active l) (lt : l < i) : v i ≠ v l := by
  have hu := h (g.number (.inl ⟨l,hl⟩))
  rw [target_eq] at hu
  simpa only [comparison, old, ite_eq_left lt] using hu

theorem neq_layer {v : Fin N → Word} {i : Fin N} (h : g.Clear v i)
    (b : Fin A) (lt : g.origin b < i) : v i ≠ g.mask b (v (g.origin b)) := by
  have hu := h (g.number (.inr (none,some b)))
  rw [target_eq] at hu
  simpa only [comparison,inverseMask,baseValue,id_eq,old,ite_eq_left lt] using hu

theorem neq_iv {v : Fin N → Word} {i : Fin N} (h : g.Clear v i) :
    v i ≠ g.iv := by
  have hu := h (g.number (.inr (none,none)))
  rw [target_eq] at hu
  exact hu

theorem origin_ne_iv {v : Fin N → Word} {a : Fin A} (h : g.Clear v (g.origin a)) :
    g.mask a (v (g.origin a)) ≠ g.iv := by
  intro he
  have hu := h (g.number (.inr (some a,none)))
  rw [target_eq] at hu
  exact hu ((g.mask a).eq_symm_apply.mpr he)

theorem origins_ne {v : Fin N → Word} {a b : Fin A} (h : g.Clear v (g.origin a))
    (lt : g.origin b < g.origin a) :
    g.mask a (v (g.origin a)) ≠ g.mask b (v (g.origin b)) := by
  intro he
  have hu := h (g.number (.inr (some a,some b)))
  rw [target_eq] at hu
  simp only [comparison,inverseMask,baseValue,old,ite_eq_left lt] at hu
  exact hu ((g.mask a).eq_symm_apply.mpr he)

def OK (v : Fin N → Word) (i : Fin N) := g.active i ∧ g.Clear v i

theorem val_inj {v : Fin N → Word} {i l : Fin N} (hi : g.OK v i) (hl : g.OK v l)
    (he : v i = v l) : i = l := by
  rcases lt_trichotomy i l with lt|eq|gt
  · exact False.elim (g.neq_prev hl.2 hi.1 lt he.symm)
  · exact eq
  · exact False.elim (g.neq_prev hi.2 hl.1 gt he)

theorem start_inj {v : Fin N → Word} {s t : Addr N A} (hs : g.earlier s (g.OK v))
    (ht : g.earlier t (g.OK v)) (he : g.atState v s = g.atState v t) : s = t := by
  cases s <;> cases t
  · rfl
  · exact False.elim (g.origin_ne_iv ht.2 he.symm)
  · exact False.elim (g.neq_iv ht.1.2 he.symm)
  · exact False.elim (g.origin_ne_iv hs.2 he)
  · rename_i a b
    rcases lt_trichotomy (g.origin a) (g.origin b) with lt|eq|gt
    · exact False.elim (g.origins_ne ht.2 lt he.symm)
    · simp only [atState,eq] at he
      exact congrArg Addr.layer (g.apart a b eq _ he)
    · exact False.elim (g.origins_ne hs.2 gt he)
  · rename_i a i
    exact False.elim (g.neq_layer ht.1.2 a (ht.2 a).1 he.symm)
  · exact False.elim (g.neq_iv hs.1.2 he)
  · rename_i i a
    exact False.elim (g.neq_layer hs.1.2 a (hs.2 a).1 he)
  · exact congrArg Addr.linked (g.val_inj hs.1 ht.1 he)

end Layers
end
end R6.R3
