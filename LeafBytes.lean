import NativeWire
import NativeTrace

/-!
# Standard leaf blocks

The numeric Raw representation used by Merkle.pair and Merkle.wrap puts
the first byte in the most significant position. Each of the 16 field
coordinates occupies four consecutive bytes with its low byte first.
R3 p.27 and R6 p.2 prescribe full 32-bit slots for hashing.
-/
set_option exponentiation.threshold 1024

namespace R6.R3
noncomputable section

/-- First byte has weight 256^n before a suffix of length n. -/
def bigBytes : (n : ℕ) → (Fin n → Fin 256) ≃ Fin (256^n)
  | 0 => show _ ≃ Fin 1 from Equiv.ofUnique _ _
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Fin 256)).symm.trans
      (((Equiv.refl _).prodCongr (bigBytes n)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ' 256 n).symm)))

/-- First byte has weight one within a 32-bit slot. -/
def littleBytes : (n : ℕ) → (Fin n → Fin 256) ≃ Fin (256^n)
  | 0 => show _ ≃ Fin 1 from Equiv.ofUnique _ _
  | n+1 => (Fin.consEquiv (fun _ : Fin (n+1) => Fin 256)).symm.trans
      ((Equiv.prodComm _ _).trans (((littleBytes n).prodCongr (Equiv.refl _)).trans
        (finProdFinEquiv.trans (finCongr (pow_succ 256 n).symm))))

theorem bigBytes_step {n : ℕ} (b : Fin 256) (t : Fin n → Fin 256) :
    (bigBytes (n+1) (Fin.cons b t)).val = (bigBytes n t).val + 256^n * b.val := by
  rw [bigBytes]
  change (bigBytes n (Fin.tail (Fin.cons b t : Fin (n+1) → Fin 256))).val + 256^n *
    ((Fin.cons b t : Fin (n+1) → Fin 256) 0).val = _
  simp

theorem littleBytes_step {n : ℕ} (b : Fin 256) (t : Fin n → Fin 256) :
    (littleBytes (n+1) (Fin.cons b t)).val = b.val + 256 * (littleBytes n t).val := by
  rw [littleBytes]
  change ((Fin.cons b t : Fin (n+1) → Fin 256) 0).val +
    256 * (littleBytes n (Fin.tail (Fin.cons b t : Fin (n+1) → Fin 256))).val = _
  simp

def byteOffset : Fin 16 × Fin 4 ≃ Fin 64 := finProdFinEquiv
def wordLE : (Fin 4 → Fin 256) ≃ Fin (2^32) := littleBytes 4
def rawBE : (Fin 64 → Fin 256) ≃ Raw := bigBytes 64

theorem byteOffset_val (j : Fin 16) (r : Fin 4) :
    (byteOffset (j,r)).val = r.val + 4*j.val := rfl

def slotsLE : (Fin 16 → Fin (2^32)) ≃ (Fin 64 → Fin 256) where
  toFun w b := wordLE.symm (w (byteOffset.symm b).1) (byteOffset.symm b).2
  invFun a j := wordLE (fun r => a (byteOffset (j,r)))
  left_inv w := by
    funext j
    simp only [Equiv.symm_apply_apply,Equiv.apply_symm_apply]
  right_inv a := by
    funext b
    simp only [Equiv.symm_apply_apply,Prod.mk.eta,Equiv.apply_symm_apply]

theorem slotsLE_apply (words : Fin 16 → Fin (2^32)) (b : Fin 64) :
    slotsLE words b = wordLE.symm (words (byteOffset.symm b).1) (byteOffset.symm b).2 := rfl

def leafCodec : (Fin 16 → Fin (2^32)) ≃ Raw := slotsLE.trans rawBE

variable {F : Type} {p : ℕ} (toFin : F ↪ Fin p) (small : p ≤ 2^31)

def slot32 (x : F) : Fin (2^32) := Fin.castLE (small.trans (by decide)) (toFin x)
def leafPack : (Fin 16 → F) ↪ Raw where
  toFun x := leafCodec (fun j => slot32 toFin small (x j))
  inj' := by
    intro x y eq
    have h := leafCodec.injective eq
    funext j
    exact toFin.injective (Fin.ext (congrArg (fun t : Fin (2^32) => t.val) (congrFun h j)))

theorem leafPack_slot (x : Fin 16 → F) (j : Fin 16) :
    (leafCodec.symm (leafPack toFin small x) j).val = (toFin (x j)).val :=
  congrArg (fun q : Fin 16 → Fin (2^32) => (q j).val)
    (leafCodec.symm_apply_apply (fun r => slot32 toFin small (x r)))

theorem leafPack_apply (x : Fin 16 → F) :
    leafPack toFin small x = leafCodec (fun j => slot32 toFin small (x j)) := rfl

theorem leafPack_byte (x : Fin 16 → F) (j : Fin 16) (r : Fin 4) :
    rawBE.symm (leafPack toFin small x) (byteOffset (j,r)) =
    wordLE.symm (slot32 toFin small (x j)) r := by
  rw [leafPack_apply, leafCodec, Equiv.trans_apply, Equiv.symm_apply_apply,
      slotsLE_apply, Equiv.symm_apply_apply]

end
end R6.R3
