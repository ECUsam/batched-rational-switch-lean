import Execution
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Numerical encodings for the R3 native format

The logical input is the 12 base-field anchor coordinates, then the 6
coordinates of the answer. Boolean corners use high bits first, with the
six row bits split into the band and the position in that band. LeafBytes
defines the separate encoding for the actual hash inputs.
-/

namespace R6.R3
noncomputable section

variable {p : ℕ} {F E : Type}

/-- The two anchors precede the claimed value in this logical encoding. -/
def nativeWire (toFin : F ↪ Fin p) (coords : E ↪ (Fin 6 → Fin p)) :
    ((Fin 12 → F) × E) ↪ (Fin 18 → Fin p) where
  toFun z := Fin.append (fun j => toFin (z.1 j)) (coords z.2)
  inj' := by
    intro x y eq
    refine Prod.ext ?_ ?_
    · funext j
      apply toFin.injective
      have h := congrFun eq (Fin.castAdd 6 j)
      simpa only [Fin.append_left] using h
    · apply coords.injective
      funext j
      have h := congrFun eq (Fin.natAdd 12 j)
      simpa only [Fin.append_right] using h

/-- The first coordinate contributes its value times 2^n to a suffix of n bits. -/
def highIndex : (n : ℕ) → (Fin n → Bool) ≃ Fin (2^n)
  | 0 => show _ ≃ Fin 1 from Equiv.ofUnique _ _
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Bool)).symm.trans
      ((finTwoEquiv.symm.prodCongr (highIndex n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 2 n).symm)))

theorem highIndex_step {n : ℕ} (b : Bool) (t : Fin n → Bool) :
    (highIndex (n+1) (Fin.cons b t)).val =
      (highIndex n t).val + 2^n * (finTwoEquiv.symm b).val := by
  rw [highIndex]
  change (highIndex n (Fin.tail (Fin.cons b t : Fin (n+1) → Bool))).val + 2^n *
    (finTwoEquiv.symm ((Fin.cons b t : Fin (n+1) → Bool) 0)).val = _
  simp

/-- Column bits are least significant. Within the row, the first two bits
choose a band and the next four select its base-field coordinate. -/
def pointIndex : (Fin 20 → Bool) ≃ Fin 4 × Fin 16 × Fin 16384 :=
  (Fin.appendEquiv 2 18).symm.trans ((highIndex 2).prodCongr
    ((Fin.appendEquiv 4 14).symm.trans ((highIndex 4).prodCongr (highIndex 14))))

def nativeEncode (lift : F ↪ E) :
    BlocksOf F 16384 ↪ ((Fin 20 → Bool) → E) where
  toFun x t := lift (x (pointIndex t).1 (pointIndex t).2.1 (pointIndex t).2.2)
  inj' := by
    intro x y eq
    funext b r j
    apply lift.injective
    have h := congrFun eq (pointIndex.symm (b,r,j))
    simpa only [Equiv.apply_symm_apply] using h

theorem nativeEncode_at (lift : F ↪ E) (x : BlocksOf F 16384)
    (b : Fin 4) (r : Fin 16) (j : Fin 16384) :
    nativeEncode lift x (pointIndex.symm (b,r,j)) = lift (x b r j) := by
  exact congrArg (fun u : Fin 4 × Fin 16 × Fin 16384 => lift (x u.1 u.2.1 u.2.2))
    (pointIndex.apply_symm_apply (b,r,j))

end
end R6.R3
