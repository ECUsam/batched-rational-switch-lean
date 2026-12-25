import SameLeaves

/-!
# Shared commitments on the conditional two-arm draw

A digest is chosen per attainable retained value, without requiring the
remainder of the class to satisfy eligibility. Only the target root has
a variable anchor block. Its restriction to the selected source band
is additive. The other bands contribute a common offset.
-/
namespace R6.R3
open Finset
open scoped Classical
noncomputable section

variable {F E : Type} {K k n : ℕ}

def rootRows (i : Block K) (z : Rest F K k i) (x : OneBand F k) (r : Fin K) (b : Fin 4) :=
  bandAt ((splitBand F k i).symm (z,x)) (b,r)

theorem rootRows_here (i : Block K) (z : Rest F K k i) (x : OneBand F k) :
    rootRows i z x i.2 i.1 = x := split_here i z x

theorem rootRows_else (i : Block K) (z : Rest F K k i) (x y : OneBand F k)
    (r : Fin K) (b : Fin 4) (ne : (b,r) ≠ i) :
    rootRows i z x r b = rootRows i z y r b :=
  (split_other i z x (b,r) ne).trans (split_other i z y (b,r) ne).symm

theorem injectEncode (i : Block K) (z : Rest F K k i)
    (encode : (Fin 4 → OneBand F k) ↪ ((Fin 20 → Bool) → E)) :
    Function.Injective (fun x => encode (rootRows i z x i.2)) := by
  intro x y eq
  have h := congrFun (encode.injective eq) i.1
  rwa [rootRows_here,rootRows_here] at h

variable [Field F]

def insertRows (F : Type) [Field F] (k : ℕ) (b : Fin 4) :
    OneBand F k →+ (Fin 4 → OneBand F k) where
  toFun x l := if l = b then x else 0
  map_zero' := by funext j; simp
  map_add' x y := by funext j; by_cases e : j = b <;> simp [e]

theorem rootRows_offset (i : Block K) (z : Rest F K k i) (x : OneBand F k) :
    rootRows i z x i.2 = insertRows F k i.1 x + rootRows i z 0 i.2 := by
  funext b
  by_cases eq : b = i.1
  · subst b
    simp [insertRows,rootRows_here]
  · have ne : (b,i.2) ≠ i := fun h => eq (congrArg Prod.fst h)
    simp [insertRows,eq,rootRows_else i z x 0 i.2 b ne]

variable (α : Fin n → F) (J : Finset (Fin n)) (i : Block K) (z : Rest F K k i)
  (dig : OneBand F k → Fin K → Word) (eligible : OneBand F k → Prop)
  (anchor : Fin K → Word → (Fin 4 → OneBand F k) →+ (Fin 12 → F))

/-- Choose a representative from eligible members when available.
This choice does not restrict the uniform sample space. -/
def commonDigest (u : (projection (k := k) α J).range) : Fin K → Word :=
  if h : ∃ x, eligible x ∧ projection α J x = u.val then dig h.choose else 0

theorem commonDigest_at
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (x : OneBand F k) (hx : eligible x) :
    commonDigest α J dig eligible ((projection α J).rangeRestrict x) = dig x := by
  let u := (projection α J).rangeRestrict x
  have h : ∃ v, eligible v ∧ projection α J v = u.val := ⟨x,hx,rfl⟩
  unfold commonDigest
  rw [dite_eq_left h]
  exact constant _ _ h.choose_spec.1 hx h.choose_spec.2

def jointAnchor (u : (projection (k := k) α J).range) :
    OneBand F k →+ (Fin 12 → F) :=
  (anchor i.2 (commonDigest α J dig eligible u i.2)).comp (insertRows F k i.1)

theorem bindingAnchor [Fintype F]
    (constant : ∀ x y, eligible x → eligible y → projection α J x = projection α J y →
      dig x = dig y)
    (x y : OneBand F k) (hx : eligible x) (hy : eligible y)
    (same : y ∈ classOf (obs (projection α J) (jointAnchor α J i dig eligible anchor)) x) :
    dig x = dig y ∧ ∀ r, anchor r (dig x r) (rootRows i z x r) =
      anchor r (dig y r) (rootRows i z y r) := by
  have h := (obs_iff _ _ x y).mp (mem_classOf.mp same)
  have pr : projection α J y = projection α J x := congrArg Prod.fst h
  have e := constant x y hx hy pr.symm
  refine ⟨e,?_⟩
  intro r
  rw [← e]
  by_cases hr : r = i.2
  · subst r
    have h1 : jointAnchor α J i dig eligible anchor ((projection α J).rangeRestrict x) y =
        jointAnchor α J i dig eligible anchor ((projection α J).rangeRestrict x) x :=
      congrArg Prod.snd h
    simp only [jointAnchor,commonDigest_at α J dig eligible constant x hx,
      AddMonoidHom.comp_apply] at h1
    rw [rootRows_offset i z x, rootRows_offset i z y, map_add, map_add, h1]
  · apply congrArg
    funext b
    exact rootRows_else i z x y r b (fun h0 => hr (congrArg Prod.snd h0))

end
end R6.R3
