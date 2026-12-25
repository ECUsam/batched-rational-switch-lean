import Site
import SnapshotPath
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.List.FinRange

/-!
# Full-height Standard binary trees: actual digest paths

The inputs to the tree are a fixed initial value, the 30-byte wrapping
address and the internal node states derived by setup. Child digests are
concatenated left first in the block. The first wrapper block has two bytes
of padding; the second carries the length 62 * 8. The index is a column
index, so its low bit selects the child at height one.
-/
namespace R6.R3.Merkle
open FrozenLog
open scoped Classical
noncomputable section

structure Params where
  iv : Word
  address : Fin (2^240)
  nodeState : ℕ → ℕ → Word

/-- Big-endian concatenation by the canonical product equivalence. -/
def pair : (Word × Word) ≃ Raw :=
  finProdFinEquiv.trans (finCongr (by decide +kernel))

def wrap : (Fin (2^240) × Word) × Fin (2^16) ≃ Raw :=
  ((Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv).trans
    (finCongr (by decide +kernel))

def branch (j : ℕ) (q : Key) : Word :=
  if j % 2 = 0 then (pair.symm q.2).1 else (pair.symm q.2).2

def top (q : Key) : Word := (wrap.symm q.2).1.2

def wrapFirst (c : Params) (digest : Word) : Key :=
  (c.iv,wrap ((c.address,digest),32768))

def wrapLast (digest : Word) : Key := (digest,496)

theorem top_wrapFirst (c : Params) (v : Word) : top (wrapFirst c v) = v := by
  simp [top, wrapFirst]

variable {F : Type} [Field F] {n K k : ℕ}
    (d : Shape F n) (x : Msg F K k) (a : Hash) (cfg : Params) (r : Fin K)

def leaf (j : Fin n) : List Key :=
  [d.addr x a 0 (r,j), d.addr x a 1 (r,j), d.addr x a 2 (r,j), d.addr x a 3 (r,j)]

def branchRoute : ℕ → ℕ → List (Key → Word)
  | 0, _ => [Prod.fst,Prod.fst,Prod.fst,Prod.fst]
  | h+1, j => branch (j/2^h) :: branchRoute h j

def route (height : ℕ) (j : Fin n) : List (Key → Word) :=
  Prod.fst :: top :: branchRoute height j.val

variable [NeZero n]

def node : ℕ → ℕ → Key
  | 0,j => d.addr x a 3 (r, Fin.ofNat n j)
  | h+1,j => (cfg.nodeState (h+1) j, pair
      (a (node h (2*j)), a (node h (2*j+1))))

def first (height : ℕ) : Key :=
  wrapFirst cfg (a (node d x a cfg r height 0))

def last (height : ℕ) : Key :=
  wrapLast (a (first d x a cfg r height))

def root (height : ℕ) : Word := a (last d x a cfg r height)

def interior (height : ℕ) : List Key :=
  (List.range height).flatMap fun h =>
    (List.range (2^(height-(h+1)))).map (node d x a cfg r (h+1))

def keys (height : ℕ) : List Key :=
  (List.finRange n).flatMap (leaf d x a r) ++ interior d x a cfg r height ++
    [first d x a cfg r height, last d x a cfg r height]

theorem mem_leaf (height : ℕ) (j : Fin n) (b : Fin 4) :
    d.addr x a b (r,j) ∈ keys d x a cfg r height := by
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  left
  apply List.mem_flatMap.mpr
  refine ⟨j,by simp,?_⟩
  fin_cases b <;> simp [leaf]

theorem mem_node (height : ℕ) (h : n = 2^height)
    (u : ℕ) (hu : u < height) (j : Fin n) :
    node d x a cfg r (u+1) (j.val / 2^(u+1)) ∈ keys d x a cfg r height := by
  have lt : j.val / 2^(u+1) < 2^(height-(u+1)) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), ← pow_add,
      Nat.sub_add_cancel (by omega : u+1 ≤ height), ← h]
    exact j.isLt
  apply List.mem_append.mpr
  left
  apply List.mem_append.mpr
  right
  apply List.mem_flatMap.mpr
  exact ⟨u,List.mem_range.mpr hu,List.mem_map.mpr ⟨_,List.mem_range.mpr lt,rfl⟩⟩

theorem branch_node (h : ℕ) (j : ℕ) :
    branch (j/2^h) (node d x a cfg r (h+1) (j/2^(h+1))) =
    a (node d x a cfg r h (j/2^h)) := by
  simp only [branch, node, Equiv.symm_apply_apply, pow_succ, ← Nat.div_div_eq_div_mul]
  split
  · congr 2
    omega
  · congr 2
    omega

theorem branchTrace (height : ℕ) (h : n = 2^height) (ks : List Key)
    (incl : ∀ q ∈ keys d x a cfg r height, q ∈ ks)
    (b : Fin 4) (j : Fin n) (u : ℕ) (hu : u ≤ height) :
    ∃ zs, Trace (fun q => q ∈ ks) a (branchRoute u j.val)
      (a (node d x a cfg r u (j.val/2^u))) zs ∧ d.addr x a b (r,j) ∈ zs := by
  induction u with
  | zero =>
    have val : Fin.ofNat n j.val = j := by
      apply Fin.ext
      exact Nat.mod_eq_of_lt j.isLt
    rw [pow_zero, Nat.div_one, node, val, branchRoute]
    let q (i : Fin 4) := d.addr x a i (r,j)
    have mem (i : Fin 4) : q i ∈ ks := incl _ (mem_leaf d x a cfg r height j i)
    refine ⟨[q 3,q 2,q 1,q 0],?_,?_⟩
    · exact ⟨q 3, [q 2,q 1,q 0], rfl, mem 3, rfl,
          q 2, [q 1,q 0], rfl, mem 2, rfl, q 1, [q 0], rfl, mem 1, rfl,
          q 0, [], rfl, mem 0, rfl, rfl⟩
    · fin_cases b <;> simp [q]
  | succ u ih =>
    obtain ⟨zs,hzs,hit⟩ := ih (by omega)
    let t := node d x a cfg r (u+1) (j.val / 2^(u+1))
    have mem : t ∈ ks := incl _ (mem_node d x a cfg r height h u hu j)
    refine ⟨t :: zs,?_,List.mem_cons_of_mem _ hit⟩
    rw [branchRoute]
    refine ⟨t,zs,rfl,mem,rfl,?_⟩
    rw [show branch (j.val / 2^u) t = _ from branch_node d x a cfg r u j.val]
    exact hzs

/-- Every band key is on the true path, with no trace assumption. -/
theorem trueTrace (height : ℕ) (h : n = 2^height) (ks : List Key)
    (incl : ∀ q ∈ keys d x a cfg r height, q ∈ ks)
    (b : Fin 4) (j : Fin n) :
    ∃ zs, Trace (fun q => q ∈ ks) a (route height j)
      (root d x a cfg r height) zs ∧ d.addr x a b (r,j) ∈ zs := by
  obtain ⟨zs,hzs,hit⟩ := branchTrace d x a cfg r height h ks incl b j height le_rfl
  rw [Nat.div_eq_of_lt (show j.val < 2^height from h ▸ j.isLt)] at hzs
  let u := first d x a cfg r height
  let v := last d x a cfg r height
  have hu : u ∈ ks := incl _ (by simp [u,keys])
  have hv : v ∈ ks := incl _ (by simp [v,keys])
  refine ⟨v :: u :: zs,?_,List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hit)⟩
  rw [route]
  refine ⟨v,u::zs,rfl,hv,rfl,u,zs,rfl,hu,rfl,?_⟩
  simp only [u,first,top_wrapFirst]
  exact hzs



def upper (height : ℕ) : List Key :=
  interior d x a cfg r height ++ [first d x a cfg r height, last d x a cfg r height]

theorem keys_eq (height : ℕ) :
    keys d x a cfg r height =
      (List.finRange n).flatMap (leaf d x a r) ++ upper d x a cfg r height := by
  simp only [keys,upper,List.append_assoc]

theorem node_in_upper (height h : ℕ) (hh : h < height)
    (j : ℕ) (hj : j < 2^(height-(h+1))) :
    node d x a cfg r (h+1) j ∈ upper d x a cfg r height :=
  List.mem_append.mpr (.inl (List.mem_flatMap.mpr
    ⟨h,List.mem_range.mpr hh,List.mem_map.mpr ⟨j,List.mem_range.mpr hj,rfl⟩⟩))

/-- The upper part of the tree is shared by two independent views whose
leaf digests agree. Every internal call and both wrapper calls, separately
in each view, use the ordinary public table. -/
theorem root_eq (d : Shape F n) (x y : Msg F K k) (ax ay a : Hash)
    (cfg : Params) (r : Fin K) (height : ℕ) (h : n = 2^height)
    (same : ∀ c, ax (d.addr x ax 3 c) = ay (d.addr y ay 3 c))
    (hx : ∀ q ∈ upper d x ax cfg r height, ax q = a q)
    (hy : ∀ q ∈ upper d y ay cfg r height, ay q = a q) :
    root d x ax cfg r height = root d y ay cfg r height := by
  have positive : 0 < 2^height := h ▸ NeZero.pos n
  have eq : ∀ u ≤ height, ∀ j < 2^(height-u),
      ax (node d x ax cfg r u j) = ay (node d y ay cfg r u j) := by
    intro u hu
    induction u with
    | zero => exact fun _ _ => same _
    | succ u ih =>
      intro j hj
      have hh : 2^(height-u) = 2^(height-(u+1)) * 2 := by
        rw [← pow_succ, show height-(u+1)+1 = height-u by omega]
      have lh : 2*j < 2^(height-u) := by omega
      have rh : 2*j+1 < 2^(height-u) := by omega
      rw [hx _ (node_in_upper d x ax cfg r height u hu j hj),
          hy _ (node_in_upper d y ay cfg r height u hu j hj)]
      simp only [node, ih (by omega) (2*j) lh, ih (by omega) (2*j+1) rh]
  have ht : 0 < 2^(height-height) := by
    rw [Nat.sub_self, pow_zero]
    omega
  have sameTop := eq height le_rfl 0 ht
  have hu : first d x ax cfg r height = first d y ay cfg r height :=
    congrArg (wrapFirst cfg) sameTop
  have hv : ax (first d x ax cfg r height) = ay (first d y ay cfg r height) := by
    rw [hx _ (by simp [upper]), hy _ (by simp [upper]), hu]
  have hw : last d x ax cfg r height = last d y ay cfg r height :=
    congrArg wrapLast hv
  unfold root
  rw [hx _ (by simp [upper]),hy _ (by simp [upper]),hw]

end
end R6.R3.Merkle
