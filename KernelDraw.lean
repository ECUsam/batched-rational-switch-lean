import ActualArm

/-!
# Affine sampling from the actual registration

For a fixed first registration there is one additive map with two components.
Its kernel uses the retained columns and the target-root anchor at the digest
already computed. Adding uniform kernel noise samples the second arm exactly,
including the diagonal event of zero noise.
-/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

theorem shiftKernel {X Y : Type} [AddCommGroup X] [Fintype X] [AddCommGroup Y] [DecidableEq Y]
    (f : X →+ Y) (x : X) (q : X → ℚ) :
    (𝔼 y ∈ classOf f x, q y) = 𝔼 t : ↥f.ker, q (x + t.val) := by
  symm
  refine expect_bij (fun (t : ↥f.ker) _ => x + t.val) ?_ (fun _ _ => rfl) ?_ ?_
  · intro t _
    exact mem_classOf.mpr (by rw [map_add, AddMonoidHom.mem_ker.mp t.property, add_zero])
  · intro t _ v _ eq
    exact Subtype.ext (add_left_cancel eq)
  · intro y hy
    have eq : f y = f x := mem_classOf.mp hy
    have mem : y - x ∈ f.ker := by rw [AddMonoidHom.mem_ker,map_sub,eq,sub_self]
    refine ⟨⟨y-x, mem⟩,mem_univ _,?_⟩
    exact add_sub_cancel _ _

variable {F : Type} [Field F] {K k n : ℕ}
  (α : Fin n → F) (J : Finset (Fin n)) (i : Block K)
  (anchor : Fin K → Word → (Fin 4 → OneBand F k) →+ (Fin 12 → F))

def jointMap (w : Word) :=
  (projection (k := k) α J).prod ((anchor i.2 w).comp (insertRows F k i.1))

theorem actualKernel [Fintype F] (dig : OneBand F k → Fin K → Word)
    (x : OneBand F k) (q : OneBand F k → ℚ) :
    (𝔼 y ∈ actualFiber α J i dig anchor x, q y) =
    𝔼 t : ↥(jointMap α J i anchor (dig x i.2)).ker, q (x + t.val) :=
  shiftKernel (jointMap α J i anchor (dig x i.2)) x q

end
end R6.R3
