import Execution
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The two native scalar anchors

A public tape and a root give two pairs of row and column weights. For
the fixed native type the root's position in a list is immaterial. Adjacent
base rows form one quadratic row. Each anchor contracts that matrix against
its pair of weights, then expands the result in the six base coordinates.
-/
namespace R6.R3
open Finset
open scoped BigOperators
noncomputable section

structure AnchorWeights (E : Type) (k : ℕ) where
  row : Fin 32 → E
  col : Fin k → E

def packedIndex : Fin 4 × Fin 8 ≃ Fin 32 := finProdFinEquiv
def pairIndex : Fin 8 × Fin 2 ≃ Fin 16 := finProdFinEquiv

variable {R F E : Type} [Field F] [Field E] {k K : ℕ}
  (lift : F →+ E) (coords : E →+ (Fin 6 → F)) (s : E)

/-- The packed entry of row 8b+r is M[16b+2r] + s M[16b+2r+1]. -/
def packedEntry (x : BlocksOf F k) (i : Fin 32) (j : Fin k) :=
  let br := packedIndex.symm i
  lift (x br.1 (pairIndex (br.2,0)) j) + s * lift (x br.1 (pairIndex (br.2,1)) j)

theorem packedEntry_at (x : BlocksOf F k) (b : Fin 4) (r : Fin 8) (j : Fin k) :
    packedEntry lift s x (packedIndex (b,r)) j =
      lift (x b (pairIndex (r,0)) j) + s * lift (x b (pairIndex (r,1)) j) := by
  simp only [packedEntry, Equiv.symm_apply_apply]

theorem packedEntry_add (x y : BlocksOf F k) (i : Fin 32) (j : Fin k) :
    packedEntry lift s (x+y) i j = packedEntry lift s x i j + packedEntry lift s y i j := by
  simp only [packedEntry,Pi.add_apply,map_add,mul_add]
  exact add_add_add_comm _ _ _ _

/-- One bilinear contraction, without conjugation. -/
def anchorValue (w : AnchorWeights E k) : BlocksOf F k →+ E where
  toFun x := ∑ i, w.row i * ∑ j, packedEntry lift s x i j * w.col j
  map_zero' := by simp [packedEntry]
  map_add' x y := by
    simp only [packedEntry_add, add_mul, sum_add_distrib, mul_add]

def joinSix : ((Fin 6 → F) × (Fin 6 → F)) →+ (Fin 12 → F) where
  toFun z := Fin.append z.1 z.2
  map_zero' := by
    funext j
    refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
    · intro i; rw [Fin.append_left]; rfl
    · intro i; rw [Fin.append_right]; rfl
  map_add' x y := by
    funext j
    refine Fin.addCases (m := 6) (n := 6) ?_ ?_ j
    · intro i; rw [Fin.append_left,Pi.add_apply,Fin.append_left,Fin.append_left]; rfl
    · intro i; rw [Fin.append_right,Pi.add_apply,Fin.append_right,Fin.append_right]; rfl

variable (weights : R → Word → Fin 2 → AnchorWeights E k)

def nativeAnchor (r : R) (_ : Fin K) (w : Word) : BlocksOf F k →+ (Fin 12 → F) :=
  joinSix.comp ((coords.comp (anchorValue lift s (weights r w 0))).prod
                (coords.comp (anchorValue lift s (weights r w 1))))

theorem nativeAnchor_apply (r : R) (i : Fin K) (w : Word) (x : BlocksOf F k) :
    nativeAnchor lift coords s weights r i w x =
    Fin.append (coords (anchorValue lift s (weights r w 0) x))
               (coords (anchorValue lift s (weights r w 1) x)) := rfl

theorem nativeAnchor_sameRoot {L : ℕ} (r : R) (i : Fin K) (j : Fin L) (w : Word) :
    nativeAnchor lift coords s weights r i w =
      nativeAnchor lift coords s weights r j w := rfl

end
end R6.R3
