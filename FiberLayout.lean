import FiberSize

/-!
# Uniform retained values and adaptive affine anchors

The second linear map may depend on the first observation. Conditioning on
all other common coins allows those coins to be fixed throughout this lemma.
No surjectivity onto either declared codomain is assumed.
-/

namespace R6.FiberLayout

open Finset
open scoped BigOperators Classical

noncomputable section

variable {X Y Z : Type} [AddCommGroup X] [AddCommGroup Y] [AddCommGroup Z]

/-- One representative for each attainable value. -/
def origin (f : X →+ Y) (u : f.range) : X := Classical.choose u.property

theorem origin_image (f : X →+ Y) (u : f.range) :
    f (origin f u) = u.val := Classical.choose_spec u.property

/-- The attainable value and an independent uniform kernel element give the
uniform input. The transversal need not be linear. -/
def restore (f : X →+ Y) : f.range × f.ker ≃ X where
  toFun p := p.2.val + origin f p.1
  invFun x := (f.rangeRestrict x, ⟨x - origin f (f.rangeRestrict x), by
    rw [AddMonoidHom.mem_ker, map_sub, origin_image]
    exact sub_self _⟩)
  left_inv := by
    rintro ⟨u,k⟩
    have hu : f.rangeRestrict (k.val + origin f u) = u := by
      apply Subtype.ext
      change f (k.val + origin f u) = u.val
      rw [map_add, origin_image, AddMonoidHom.mem_ker.mp k.property, zero_add]
    exact Prod.ext hu (Subtype.ext (by
      change k.val + origin f u - origin f (f.rangeRestrict (k.val + origin f u)) = k.val
      rw [hu, add_sub_cancel_right]))
  right_inv x := sub_add_cancel _ _

theorem observe (f : X →+ Y) (u : f.range) (k : f.ker) :
    f (restore f (u,k)) = u.val := by
  change f (k.val + origin f u) = u.val
  rw [map_add, origin_image, AddMonoidHom.mem_ker.mp k.property, zero_add]

/-- Once the retained values are known, only the action of the anchor on
the kernel is relevant. -/
def remaining (f : X →+ Y) (g : f.range → X →+ Z) (u : f.range) :
    f.ker →+ Z := (g u).comp f.ker.subtype

def join (f : X →+ Y) (g : f.range → X →+ Z) (u : f.range)
    (v : (remaining f g u).range) (k : (remaining f g u).ker) : X :=
  restore f (u, restore (remaining f g u) (v,k))

/-- The anchor offsets are fixed once the retained values are known. -/
theorem coordinates (f : X →+ Y) (g : f.range → X →+ Z) (offset : f.range → Z)
    (u : f.range) (v : (remaining f g u).range) (k : (remaining f g u).ker) :
    f (join f g u v k) = u.val ∧
      g u (join f g u v k) + offset u = v.val + g u (origin f u) + offset u := by
  refine ⟨observe f u _, ?_⟩
  change g u ((restore (remaining f g u) (v,k)).val + origin f u) + offset u = _
  rw [map_add]
  have h : g u (restore (remaining f g u) (v,k)).val = v.val :=
    observe (remaining f g u) v k
  rw [h]

/-- A deterministic relabeling for the retained-values part of a tape layout.
The second component types vary with the public retained values. -/
def relabel (f : X →+ Y) (g : f.range → X →+ Z) :
    (Σ u : f.range, (remaining f g u).range × (remaining f g u).ker) ≃ X :=
  let e : (Σ u : f.range, (remaining f g u).range × (remaining f g u).ker) ≃
      f.range × f.ker :=
    { toFun := fun z => (z.1, restore (remaining f g z.1) z.2)
      invFun := fun z => ⟨z.1, (restore (remaining f g z.1)).symm z.2⟩
      left_inv := by
        rintro ⟨u,p⟩
        simp only [Equiv.symm_apply_apply]
      right_inv := by
        rintro ⟨u,k⟩
        simp only [Equiv.apply_symm_apply] }
  e.trans (restore f)

theorem relabel_apply (f : X →+ Y) (g : f.range → X →+ Z) (u : f.range)
    (v : (remaining f g u).range) (k : (remaining f g u).ker) :
    relabel f g ⟨u,v,k⟩ = join f g u v k := rfl

variable [Fintype X]

theorem uniform (f : X →+ Y) (score : X → ℚ) :
    (𝔼 x, score x) = 𝔼 u : f.range, 𝔼 k : f.ker, score (restore f (u,k)) := by
  have h := Fintype.expect_equiv (restore f) (fun z => score (restore f z)) score (fun _ => rfl)
  rw [← h, ← univ_product_univ, expect_product]

/-- Average over the attainable retained values, then the attainable anchor
values, then the residual fiber. The identity holds for any rational score. -/
theorem disintegrate (f : X →+ Y) (g : f.range → X →+ Z) (score : X → ℚ) :
    (𝔼 x, score x) =
      𝔼 u : f.range, 𝔼 v : (remaining f g u).range, 𝔼 k : (remaining f g u).ker,
        score (join f g u v k) := by
  rw [uniform f]
  apply expect_congr rfl
  intro u _
  exact uniform (remaining f g u) (fun w => score (restore f (u,w)))

end
end R6.FiberLayout