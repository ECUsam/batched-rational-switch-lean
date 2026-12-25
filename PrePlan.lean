import Swap

/-!
# Raw-coordinate first-read plan for R3

Start with the setup cell. For the selected root, the key of each band
can be computed from the cache of all preceding bands. The plan queries
all columns of each preceding band before it marks the proposed sites.
Even on non-separated tapes the prefix does not mark a visited site fresh.
-/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1500000
namespace R6.R3
open Finset FrozenLog ReaderTree
open scoped Classical
noncomputable section

namespace PrePlan

def put (cache : Hash) (q : Key) (v : Word) : Hash :=
  fun t => if t = q then v else cache t

def readList (cont : Hash → PreRead Key Word) :
    List Key → Hash → PreRead Key Word
  | [], c => cont c
  | q :: qs, c => .read q fun v => readList cont qs (put c q v)

def fill (a c : Hash) (qs : List Key) : Hash :=
  fun q => if q ∈ qs then a q else c q

theorem readList_fresh (a c : Hash) (cont : Hash → PreRead Key Word)
    (qs : List Key) (q : Key) :
    PreRead.fresh a (readList cont qs c) q ↔
      q ∉ qs ∧ PreRead.fresh a (cont (fill a c qs)) q := by
  induction qs generalizing c with
  | nil =>
    have he : fill a c [] = c := by funext t; simp [fill]
    simp [readList,he]
  | cons k ks ih =>
    have eq : fill a (put c k (a k)) ks = fill a c (k :: ks) := by
      funext t
      by_cases hk : t = k
      · subst t
        simp [put,fill]
      · simp [put,fill,hk]
    simp only [readList,PreRead.fresh,ih,eq]
    simp [and_assoc]

variable {F : Type} [Field F] {n K k : ℕ}
    (d : Shape F n) (m : Msg F K k) (i : Block K) (J : Finset (Fin n))

def bandKeys (a : Hash) (b : Fin 4) := (List.finRange n).map
  fun j => d.addr m a b (i.2,j)

def stages : ℕ → ℕ → Hash → PreRead Key Word
  | 0, _, c => .mark (removed J (fun j => d.addr m c i.1 (i.2,j)))
  | f+1, s, c =>
    readList (stages f (s+1)) (bandKeys d m i c (Fin.ofNat 4 s)) c

def plan : PreRead Key Word :=
  .read d.setup (fun v => stages d m i J i.1.val 0 (fun _ => v))

def known (a c : Hash) (s : ℕ) : Prop :=
  c d.setup = a d.setup ∧ ∀ b : Fin 4, b.val < s → ∀ j,
    c (d.addr m a b (i.2,j)) = a (d.addr m a b (i.2,j))

theorem advance (a c : Hash) (b : Fin 4) (h : known d m i a c b.val) :
    ∀ j, d.addr m c b (i.2,j) = d.addr m a b (i.2,j) := by
  apply d.addr_stable m (b,i.2) a c _ b le_rfl
  rintro q (rfl|⟨l,hl,j,rfl⟩)
  · exact h.1
  · exact h.2 l hl j

theorem bandKeys_iff (a : Hash) (b : Fin 4) (q : Key) :
    q ∈ bandKeys d m i a b ↔ ∃ j, d.addr m a b (i.2,j) = q := by
  simp [bandKeys]

theorem filled (a c : Hash) (b : Fin 4) (h : known d m i a c b.val) :
    known d m i a (fill a c (bandKeys d m i a b)) (b.val + 1) := by
  constructor
  · simp [fill,h.1]
  · intro l hl j
    by_cases eq : l = b
    · subst l
      exact ite_eq_left ((bandKeys_iff d m i a b _).mpr ⟨j,rfl⟩)
    · have old := h.2 l (by omega) j
      simp [fill,old]

def remaining (a : Hash) (s : ℕ) (q : Key) :=
  ∀ b : Fin 4, s ≤ b.val → b < i.1 → ∀ j, d.addr m a b (i.2,j) ≠ q

theorem stages_fresh (a c : Hash) (f s : ℕ) (len : s+f = i.1.val)
    (h : known d m i a c s) (q : Key) :
    PreRead.fresh a (stages d m i J f s c) q ↔
      remaining d m i a s q ∧ removed J (fun j => d.addr m a i.1 (i.2,j)) q := by
  induction f generalizing s c with
  | zero =>
    simp only [Nat.add_zero] at len
    subst s
    have eq := advance d m i a c i.1 h
    have vac : remaining d m i a i.1.val q := fun l he hl => by omega
    simp [stages,PreRead.fresh,eq,vac]
  | succ f ih =>
    let b : Fin 4 := ⟨s,by omega⟩
    have he : Fin.ofNat 4 s = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    have eq : bandKeys d m i c b = bandKeys d m i a b := by
      simp only [bandKeys,advance d m i a c b h]
    have hr : remaining d m i a s q ↔
        q ∉ bandKeys d m i a b ∧ remaining d m i a (s+1) q := by
      rw [bandKeys_iff]
      have hb : b.val = s := rfl
      constructor
      · intro ok
        exact ⟨fun ⟨j,hj⟩ => ok b (le_of_eq hb.symm) (by omega) j hj,
          fun l hl lt => ok l (by omega) lt⟩
      · rintro ⟨no,ok⟩ l hl lt j hj
        by_cases same : l = b
        · subst l
          exact no ⟨j,hj⟩
        · exact ok l (by omega) lt j hj
    rw [stages,he,eq,readList_fresh,ih _ (s+1) (by omega) (filled d m i a c b h),hr,and_assoc]

theorem plan_fresh (a : Hash) (ready : (d.schedule m i).ready J a) :
    PreRead.fresh a (plan d m i J) = removed J (fun j => d.addr m a i.1 (i.2,j)) := by
  have h : known d m i a (fun _ => a d.setup) 0 := ⟨rfl,fun _ impossible => by omega⟩
  funext q
  apply propext
  simp only [plan,PreRead.fresh,stages_fresh d m i J a _ i.1.val 0 (by omega) h]
  refine ⟨fun ht => ht.2.2, fun ht => ?_⟩
  obtain ⟨j,hj,rfl⟩ := ht
  have no := ready.2 j hj
  refine ⟨fun eq => no (.inl eq),?_,⟨j,hj,rfl⟩⟩
  exact fun b _ hb t eq => no (.inr ⟨b,hb,t,eq.symm⟩)

end PrePlan
end
end R6.R3
