import PrefixAddress

/-! Symbolic evaluation of a native R3 prefix. One layer-opening
address may be shared by many roots. Payload blocks are unconstrained
except for the injective encodings required at each physical location. -/
namespace R6.R3
open Finset
open scoped Classical BigOperators
noncomputable section

variable {R Key Bytes F : Type} {N A K n : ℕ}

/-- Byte encodings for the compression interface. `joinLeft` uses
only the first of the two child digests. -/
structure Blocks (Key Bytes F : Type) (N : ℕ) where
  pair : (Word × Bytes) ↪ Key
  setup : Fin N ↪ Bytes
  wrap : Word ↪ Bytes
  apart : ∀ i v, setup i ≠ wrap v
  leaf : (Fin 16 → F) ↪ Bytes
  join : Word → Word → Bytes
  joinLeft : ∀ a b c d, join a b = join c d → a = c
  last : Bytes

inductive Op (N A K n : ℕ)
  | setup
  | first (c : Coord K n)
  | parent (a : Fin A) (left right : Fin N)
  | wrap (top : Fin N)
  | next (prev : Fin N) (payload : Option (Label K n))

/-- The identity of a call in the syntax, before sampling a public table. -/
inductive Tag (N K n : ℕ)
  | setup (i : Fin N)
  | first (c : Coord K n)
  | parent (left : Fin N)
  | wrap (top : Fin N)
  | next (prev : Fin N)

def Op.tag (i : Fin N) : Op N A K n → Tag N K n
  | .setup => .setup i
  | .first c => .first c
  | .parent _ left _ => .parent left
  | .wrap top => .wrap top
  | .next prev _ => .next prev

def Op.addr (cell : Fin n ↪ Fin A) : Op N A K n → Addr N A
  | .setup => .initial
  | .first c => .layer (cell c.2)
  | .parent a _ _ => .layer a
  | .wrap _ => .initial
  | .next p _ => .linked p

def Op.body (blk : Blocks Key Bytes F N) (piece : Label K n → Fin 16 → F)
    (v : Fin N → Word) (i : Fin N) : Op N A K n → Bytes
  | .setup => blk.setup i
  | .first c => blk.leaf (piece (0,c))
  | .parent _ l r => blk.join (v l) (v r)
  | .wrap u => blk.wrap (v u)
  | .next _ (some a) => blk.leaf (piece a)
  | .next _ none => blk.last

def Op.ordered (P : Fin N → Prop) : Op N A K n → Prop
  | .parent _ l r => P l ∧ P r
  | .wrap top => P top
  | _ => True

def Op.valid (cell : Fin n ↪ Fin A) : Op N A K n → Prop
  | .parent a _ _ => ∀ j, cell j ≠ a
  | _ => True

/-- Syntactic well-formedness only. Distinct keys or outputs are not fields. -/
structure Machine (R Key Bytes F : Type) (N A K n : ℕ) where
  g : Layers N A
  blk : Blocks Key Bytes F N
  cell : Fin n ↪ Fin A
  piece : R → Label K n → Fin 16 → F
  op : Fin N → Op N A K n
  valid : ∀ i, g.active i → (op i).valid cell
  addrOrder : ∀ i, g.active i → g.earlier ((op i).addr cell) (· < i)
  bodyOrder : ∀ i, g.active i → (op i).ordered (· < i)
  usedOnce : ∀ i j, g.active i → g.active j → (op i).tag i = (op j).tag j → i = j

namespace Machine
variable (d : Machine R Key Bytes F N A K n)

def eval (i : Fin N) (r : R) (v : Fin N → Word) : Key :=
  d.blk.pair (d.g.atState v ((d.op i).addr d.cell),
    (d.op i).body d.blk (d.piece r) v i)

/-- One forward, adaptive evaluation with no look-ahead. -/
def key (i : Fin N) (r : R) (a : Key → Word) : Key :=
  d.eval i r (fun l => if _h : l < i then a (key l r a) else d.g.iv)
termination_by i.val
decreasing_by exact _h

def values (z : R × (Key → Word)) (i : Fin N) : Word := z.2 (d.key i z.1 z.2)

theorem step (i : Fin N) (z : R × (Key → Word)) :
    d.key i z.1 z.2 = d.eval i z.1 (d.g.old (d.values z) i) := by
  rw [key]
  congr 1

def plan : PrefixPlan R Key N where
  key := d.key
  target i j r t := d.g.target i j (d.values (r,t))
  causal := by
    intro i r a b h
    have same (l : Fin N) (hl : l ≤ i) : d.key l r a = d.key l r b := by
      induction l using WellFoundedLT.induction with
      | ind m ih =>
        refine (d.step m (r,a)).trans ((congrArg (d.eval m r) ?_).trans (d.step m (r,b)).symm)
        funext p
        by_cases hp : p < m
        · have pi := lt_of_lt_of_le hp hl
          simp only [Layers.old,ite_eq_left hp,values]
          exact (h p pi).trans (congrArg b (ih p hp pi.le))
        · simp only [Layers.old,ite_eq_right hp]
    have old : d.g.old (d.values (r,a)) i = d.g.old (d.values (r,b)) i := by
      funext l
      by_cases hl : l < i
      · simp only [Layers.old,ite_eq_left hl,values]
        exact (h l hl).trans (congrArg b (same _ hl.le))
      · simp only [Layers.old,ite_eq_right hl]
    constructor
    · exact (d.step i (r,a)).trans ((congrArg (d.eval i r) old).trans (d.step i (r,b)).symm)
    · intro j
      unfold Layers.target
      rw [old]

theorem render (i : Fin N) (hi : d.g.active i) (z : R × (Key → Word)) :
    d.key i z.1 z.2 = d.eval i z.1 (d.values z) := by
  rw [step]
  have ha := d.addrOrder i hi
  have hb := d.bodyOrder i hi
  unfold eval
  congr 2
  · cases e : (d.op i).addr d.cell <;> rw [e] at ha <;> simp only [Layers.atState, Layers.earlier, Layers.old] at *
    · rw [ite_eq_left ha]
    · exact ite_eq_left ha.1
  · cases e : d.op i <;> rw [e] at hb <;> simp only [Op.body,Op.ordered,Layers.old] at *
    · rw [ite_eq_left hb.1, ite_eq_left hb.2]
    · rw [ite_eq_left hb]
    · rename_i u label
      cases label <;> rfl

def NoRepeat (r : R) := ∀ x y : Coord K n, x.2 = y.2 →
    d.piece r (0,x) = d.piece r (0,y) → x = y

/-- Equality of actual keys, given a clear prefix, implies equality
of the symbolic addresses and then equality of the call identities. -/
theorem tagEq {r : R} {v : Fin N → Word} (no : d.NoRepeat r)
    {i j : Fin N} (u w : Op N A K n)
    (hu : u.valid d.cell) (hw : w.valid d.cell)
    (au : d.g.earlier (u.addr d.cell) (d.g.OK v))
    (aw : d.g.earlier (w.addr d.cell) (d.g.OK v))
    (bu : u.ordered (d.g.OK v)) (bw : w.ordered (d.g.OK v))
    (ha : d.g.atState v (u.addr d.cell) = d.g.atState v (w.addr d.cell))
    (hb : u.body d.blk (d.piece r) v i = w.body d.blk (d.piece r) v j) :
    u.tag i = w.tag j := by
  have h := d.g.start_inj au aw ha
  cases u <;> cases w <;> simp only [Op.addr,Addr.layer.injEq,
    Addr.linked.injEq, reduceCtorEq] at h
  · exact congrArg Tag.setup (d.blk.setup.injective hb)
  · exact False.elim (d.blk.apart _ _ hb)
  · exact congrArg Tag.first (no _ _ (d.cell.injective h) (d.blk.leaf.injective hb))
  · exact False.elim (hw _ h)
  · exact False.elim (hu _ h.symm)
  · exact congrArg Tag.parent (d.g.val_inj bu.1 bw.1 (d.blk.joinLeft _ _ _ _ hb))
  · exact False.elim (d.blk.apart _ _ hb.symm)
  · exact congrArg Tag.wrap (d.g.val_inj bu bw (d.blk.wrap.injective hb))
  · exact congrArg Tag.next h

end Machine
end
end R6.R3
