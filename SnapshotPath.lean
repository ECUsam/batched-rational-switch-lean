import CoupledBinding

/-!
# First-snapshot availability from deterministic pointer paths

The routing list starts with the packaging record, follows child addresses
towards a chosen leaf and follows its band chain. A selector obtains the next
digest from a key. The last selector's output is unused. The log contains
exactly the keys visible at the snapshot, independently of later reads.
-/

namespace R6

open Finset ReaderTree
open scoped BigOperators Classical
noncomputable section

namespace FrozenLog

variable {K V : Type} {n : ℕ}

/-- A chain contains one actual input per routing instruction. -/
def Trace (seen : K → Prop) (reply : K → V) :
    List (K → V) → V → List K → Prop
  | [], _, ks => ks = []
  | sel :: path, a, ks =>
    ∃ k tail, ks = k :: tail ∧ seen k ∧ reply k = a ∧ Trace seen reply path (sel k) tail

/-- The partial log uses the same keys and outputs, with a specified set removed.
Uniqueness of full-log producers makes every partial path coincide with the
honest one. This is a deterministic assertion at one frozen prefix. -/
theorem matchPath {seen del : K → Prop} {ideal actual : K → V}
    (single : ∀ k l, seen k → seen l → ideal k = ideal l → k = l)
    (same : ∀ k, ¬del k → ideal k = actual k)
    {route : List (K → V)} {root : V} {ks ls : List K}
    (full : Trace seen ideal route root ks)
    (part : Trace (fun k => seen k ∧ ¬del k) actual route root ls) :
    ks = ls ∧ ∀ k ∈ ks, ¬del k := by
  induction route generalizing root ks ls with
  | nil =>
    simp only [Trace] at full part
    simp [full, part]
  | cons sel route ih =>
    rw [Trace] at full part
    obtain ⟨k,kt,rfl,hk,ek,tk⟩ := full
    obtain ⟨l,lt,rfl,⟨hl,ret⟩,el,tl⟩ := part
    have eq : k = l := single _ _ hk hl (ek.trans ((same l ret).trans el).symm)
    subst l
    obtain ⟨ht,safe⟩ := ih tk tl
    refine ⟨congrArg (List.cons k) ht, ?_⟩
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hm
    · exact ret
    · exact safe c hm

/-- Exactly the designated keys of the target band outside the retained set. -/
def removed (J : Finset (Fin n)) (key : Fin n → K) (k : K) : Prop :=
  ∃ j, j ∉ J ∧ key j = k

/-- Readable columns are computed from the retained log and the actual table.
The extracted column payload is irrelevant to the upper bound on its size. -/
def readable (seen del : K → Prop) (actual : K → V) (root : V)
    (route : Fin n → List (K → V)) : Finset (Fin n) :=
  univ.filter (fun j => ∃ ks, Trace (fun k => seen k ∧ ¬del k) actual (route j) root ks)

end FrozenLog

open FrozenLog

/-- A deterministic honest path certificate and an independent stateless
verification experiment. Only the full log needs the path specification;
the partial readable set is derived, not supplied by the caller. -/
structure PathSnapshot {Ω : Type} (event : Ω → Prop) (eps : ℚ)
    {n : ℕ} (J : Finset (Fin n)) (threshold : ℕ) : Type 1 where
  Run : Type
  [space : Fintype Run]
  [inhabited : Nonempty Run]
  Key : Type
  Answer : Type
  bandKey : Run → Fin n → Key
  actual : Run → Key → Answer
  replies : Run → Key → Answer
  seen : Run → Key → Prop
  clean : Run → Prop
  root : Run → Answer
  route : Run → Fin n → List (Key → Answer)
  program : Run → ReaderTree Key Answer
  single : ∀ w, clean w → ∀ k l, seen w k → seen w l →
    localResponses (actual w) (replies w) (removed J (bandKey w)) k =
    localResponses (actual w) (replies w) (removed J (bandKey w)) l → k = l
  trace : ∀ w, clean w → ∀ j, ∃ ks,
    Trace (seen w) (localResponses (actual w) (replies w) (removed J (bandKey w)))
      (route w j) (root w) ks ∧ bandKey w j ∈ ks
  coupling : TableCoupling event actual
    (fun w => localResponses (actual w) (replies w) (removed J (bandKey w)))
    (fun w => removed J (bandKey w)) clean program
  security : (𝔼 w, armFlag (accepts (actual w) (program w) ∧
    (readable (seen w) (removed J (bandKey w)) (actual w) (root w) (route w)).card <
      threshold)) ≤ eps

attribute [instance] PathSnapshot.space PathSnapshot.inhabited

namespace PathSnapshot
variable {Ω : Type} {event : Ω → Prop} {eps : ℚ} {n threshold : ℕ}
  {J : Finset (Fin n)}

/-- Realize the snapshot interface. Neither the erased-key relation nor
partial-chain consistency is an input field of PathSnapshot. -/
def toGame (d : PathSnapshot event eps J threshold) :
    CoupledSnapshot event eps J.card threshold where
  Run := d.Run
  Key := d.Key
  Answer := d.Answer
  n := n
  retained := J
  size := rfl
  ideal w := localResponses (d.actual w) (d.replies w) (removed J (d.bandKey w))
  actual := d.actual
  deleted w := removed J (d.bandKey w)
  clean := d.clean
  program := d.program
  bandKey := d.bandKey
  erased := fun _ _ j out => ⟨j,out,rfl⟩
  readable w := readable (d.seen w) (removed J (d.bandKey w)) (d.actual w) (d.root w)
    (d.route w)
  chain := by
    intro w hw j hj
    obtain ⟨ks,hks,member⟩ := d.trace w hw j
    obtain ⟨ls,hls⟩ := (mem_filter.mp hj).2
    have same : ∀ k, ¬removed J (d.bandKey w) k →
        localResponses (d.actual w) (d.replies w) (removed J (d.bandKey w)) k =
        d.actual w k := by
      intro k hk
      simp [localResponses, hk]
    exact (matchPath (d.single w hw) same hks hls).2 _ member
  coupling := d.coupling
  security := d.security

theorem bound [Fintype Ω] [DecidablePred event]
    (d : PathSnapshot event eps J threshold) (hr : J.card < threshold) :
    (𝔼 a, if event a then (1 : ℚ) else 0) ≤ eps :=
  d.toGame.bound hr

end PathSnapshot

end
end R6