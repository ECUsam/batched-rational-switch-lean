import StdSlots

/-! Standard 256-byte columns, two-child blocks, wrapping and setup.
The layer masks apply the low word to the first 32 big-endian bits.
The high word is zero throughout this instance. -/
namespace R6.R3.StdTree
open scoped Classical
noncomputable section

def address (kind h : ℕ) (hk : kind < 4) (hh : h < 256) : Fin (2^240) :=
  ⟨0x43535433 * 2^208 + kind * 2^200 + h * 2^192 + 2^169 + 2^112, by omega⟩

def tag (i : Loc) : Fin (2^240) :=
  if hi : i.val < 18 then address (if i.val = 0 then 0 else 1) i.val
    (by split <;> decide) (by omega)
  else ⟨i.val,lt_trans i.isLt (by decide +kernel : N < 2^240)⟩

theorem tag_inj : Function.Injective tag := by
  intro i j e
  have ea := congrArg Fin.val e
  clear e
  have bi := i.isLt
  have bj := j.isLt
  unfold N limit at bi bj
  apply Fin.ext
  by_cases hi : i.val < 18 <;> by_cases hj : j.val < 18 <;>
    simp [tag,hi,hj,address] at ea <;> (try split_ifs at ea) <;> omega

def setupRaw (i : Loc) : Raw := Merkle.wrap ((tag i,⟨2^255,by decide +kernel⟩),240)
def wrapAddr := address 3 18 (by decide) (by decide)
def wrapRaw (v : Word) := Merkle.wrap ((wrapAddr,v),32768)
def init (iv : Word) (i : Loc) : Key := (iv,setupRaw i)
def start (h : Fin 18) : Loc := ⟨h.val,by unfold N limit; omega⟩
def setup (iv : Word) : List Key := (List.finRange 18).map fun h => init iv (start h)

theorem early (iv : Word) (h : Fin 18) : init iv (start h) ∈ setup iv :=
  List.mem_map.mpr ⟨h,by simp,rfl⟩

def blocks {F : Type} (pack : (Fin 16 → F) ↪ Raw) : Blocks Key Raw F N where
  pair := Function.Embedding.refl _
  setup := ⟨setupRaw,by
    intro i j e
    exact tag_inj (congrArg (fun z => z.1.1) (Merkle.wrap.injective e))⟩
  wrap := ⟨wrapRaw,by
    intro i j e
    exact congrArg (fun z => z.1.2) (Merkle.wrap.injective e)⟩
  apart := by
    intro i v e
    have he : (240 : Fin (2^16)) = 32768 := congrArg Prod.snd (Merkle.wrap.injective e)
    exact (by decide +kernel : (240 : Fin (2^16)) ≠ 32768) he
  leaf := pack
  join x y := Merkle.pair (x,y)
  joinLeft _ _ _ _ e := congrArg Prod.fst (Merkle.pair.injective e)
  last := 496

def index (j : Col) : Word := ⟨j.val * 2^224,by omega⟩

def xor (x y : Word) : Word := (BitVec.ofFin x ^^^ BitVec.ofFin y).toFin

theorem xor_twice (x y : Word) : xor (xor x y) y = x := by
  simp only [xor,BitVec.ofFin_toFin,BitVec.xor_assoc,BitVec.xor_self,
    BitVec.xor_zero,BitVec.toFin_ofFin]

theorem xor_swap (x y : Word) : xor x y = xor y x := by
  unfold xor
  rw [BitVec.xor_comm]

def mask (j : Col) : Word ≃ Word :=
  ⟨fun x => xor x (index j),fun x => xor x (index j),
    fun x => xor_twice x _,fun x => xor_twice x _⟩

theorem mask_inj (j k : Col) (x : Word) (e : mask j x = mask k x) : j = k := by
  change xor x (index j) = xor x (index k) at e
  rw [xor_swap x _,xor_swap x _] at e
  have he := congrArg (fun y => xor y x) e
  simp only [xor_twice] at he
  have eq : j.val * 2^224 = k.val * 2^224 := congrArg Fin.val he
  exact Fin.ext (Nat.eq_of_mul_eq_mul_right (by decide +kernel : 0 < 2^224) eq)

def cellLoc (h : Fin 18) (j : Col) : Fin A :=
  ⟨h.val * 131072 + j.val,by unfold A; omega⟩

def cell : Col ↪ Fin A := ⟨cellLoc 0,by
  intro j k e
  apply Fin.ext
  simpa [cellLoc] using congrArg Fin.val e⟩

def height (i : Fin A) : Fin 18 := ⟨i.val / 131072,(Nat.div_lt_iff_lt_mul (by decide)).mpr i.isLt⟩
def column (i : Fin A) : Col := ⟨i.val % 131072,Nat.mod_lt _ (by decide)⟩
@[simp] theorem height_loc (h : Fin 18) (j : Col) : height (cellLoc h j) = h := by
  apply Fin.ext
  simp only [height,cellLoc]
  rw [Nat.add_comm, Nat.mul_comm h.val, Nat.add_mul_div_left _ _ (by decide),
      Nat.div_eq_of_lt j.isLt, Nat.zero_add]
@[simp] theorem column_loc (h : Fin 18) (j : Col) : column (cellLoc h j) = j := by
  apply Fin.ext
  simp only [column,cellLoc]
  rw [Nat.add_comm, Nat.mul_comm h.val, Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt j.isLt]

theorem cardBound {n len : ℕ} (P : Fin n → Prop)
    (hP : ∀ i, P i → i.val < len) : Fintype.card {i // P i} ≤ len := by
  let f : {i : Fin n // P i} → Fin len := fun i => ⟨i.val.val,hP _ i.property⟩
  have h := Fintype.card_le_of_injective f (fun i j e =>
    Subtype.ext (Fin.ext (congrArg (Fin.val (n:=len)) e)))
  rw [Fintype.card_fin] at h
  exact h

def liveLayers {n a : ℕ} (iv : Word) (len : ℕ) (bound : len + (a+1)*(a+1) ≤ n)
    (initFn : Fin a → Fin n) (maskFn : Fin a → Word ≃ Word)
    (he : ∀ i j, initFn i = initFn j → ∀ x, maskFn i x = maskFn j x → i = j) :
    Layers n a where
  active i := i.val < len
  downward _ h _ lt := Nat.lt_trans lt h
  iv := iv
  origin := initFn
  mask := maskFn
  apart := he
  capacity := Nat.le_trans (Nat.add_le_add_right
    (cardBound (len:=len) (fun i : Fin n => i.val < len) (fun _ h => h)) _) bound

theorem apart (i j : Fin A) (e : start (height i) = start (height j))
    (x : Word) (ex : mask (column i) x = mask (column j) x) : i = j := by
  have ea : i.val / 131072 = j.val / 131072 := congrArg Fin.val e
  have eb : i.val % 131072 = j.val % 131072 := congrArg Fin.val (mask_inj _ _ x ex)
  apply Fin.ext
  exact (Nat.mod_add_div i.val 131072).symm.trans (by rw [ea,eb,Nat.mod_add_div])

def layers (iv : Word) : Layers N A :=
  liveLayers iv cap (by decide +kernel) (fun i => start (height i))
    (fun i => mask (column i)) apart

end
end R6.R3.StdTree