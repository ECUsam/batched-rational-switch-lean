import ByKey
import MaskReplay

/-!
# Pre-read accounting

The actual preparatory reads are already in the retained forest prefix.
Prepending them to the simulator preserves the whole ledger, including
registrations made during a later, potentially adaptive builder run.
The lemma works for either raw-key private cells or per-column spares.
-/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000
namespace R6.R3
open Finset FrozenLog
open scoped Classical
noncomputable section

namespace PrePlan

def reads (a : Hash) : PreRead Key Word → List Key
  | .mark _ => []
  | .read q f => q :: reads a (f (a q))

theorem reads_old (a : Hash) (t : PreRead Key Word) (q : Key) (hq : q ∈ reads a t) :
    ¬PreRead.fresh a t q := by
  induction t with
  | mark => simp [reads] at hq
  | read k f ih =>
    intro fresh
    rcases List.mem_cons.mp hq with same | mem
    · exact fresh.1 same
    · exact ih _ mem fresh.2

theorem reads_eq (a b : Hash) (t : PreRead Key Word)
    (same : ∀ q, ¬PreRead.fresh a t q → b q = a q) :
    reads a t = reads b t := by
  induction t with
  | mark => rfl
  | read q f ih =>
    have eq := same q (by simp [PreRead.fresh])
    simp only [reads,eq]
    exact congrArg (List.cons q) (ih _ (fun l h => same l (fun hf => h hf.2)))

theorem reads_list (a c : Hash) (cont : Hash → PreRead Key Word) (qs : List Key) :
    reads a (readList cont qs c) = qs ++ reads a (cont (fill a c qs)) := by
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
    rw [readList,reads,ih,eq,List.cons_append]

variable {F : Type} [Field F] {n K k : ℕ}
    (d : Shape F n) (m : Msg F K k) (i : Block K) (J : Finset (Fin n))

theorem reads_stages (a c : Hash) (f s : ℕ) (len : s+f = i.1.val)
    (h : known d m i a c s) (q : Key) (hq : q ∈ reads a (stages d m i J f s c)) :
    d.prior m i a q := by
  induction f generalizing s c with
  | zero => simp [stages,reads] at hq
  | succ f ih =>
    let b : Fin 4 := ⟨s,by omega⟩
    have he : Fin.ofNat 4 s = b := Fin.ext (Nat.mod_eq_of_lt b.isLt)
    have eq : bandKeys d m i c b = bandKeys d m i a b := by
      simp only [bandKeys,advance d m i a c b h]
    rw [stages,he,eq,reads_list] at hq
    rcases List.mem_append.mp hq with mem | mem
    · obtain ⟨j,hj⟩ := (bandKeys_iff d m i a b q).mp mem
      have hb : b.val = s := rfl
      exact .inr ⟨b,by omega,j,hj.symm⟩
    · exact ih _ (s+1) (by omega) (filled d m i a c b h) mem

theorem reads_plan (a : Hash) (q : Key) (hq : q ∈ reads a (plan d m i J)) :
    d.prior m i a q := by
  have h : known d m i a (fun _ => a d.setup) 0 := ⟨rfl,fun _ impossible => by omega⟩
  rcases List.mem_cons.mp hq with eq | mem
  · exact .inl eq
  · exact reads_stages d m i J a _ i.1.val 0 (by omega) h q mem

end PrePlan

theorem prep_state {A B R : Type} (p : Policy A B R) (ks : List A) :
    log p (prep ks) = {initial with keys := ks.toFinset} := by
  induction ks using List.reverseRecOn with
  | nil => simp [log,prep,initial]
  | append_singleton ks k ih =>
    have eq : (prep (ks ++ [k]) : List (Action A B R)) = prep ks ++ [.compress k] := by
      simp [prep]
    rw [eq,log_snoc,ih]
    simp [step]

theorem extra_log {A B R : Type} (p : Policy A B R) (xs ks : List A) (del : A → Prop)
    (rs : List R) (tail : List (Action A B R))
    (sub : ∀ q ∈ xs, q ∈ ks ∧ ¬del q) :
    log p (prep xs ++ multiPartial ks del rs tail) = log p (multiPartial ks del rs tail) := by
  let ys := ks.filter (fun q => decide (¬del q))
  have sub' : xs.toFinset ⊆ ys.toFinset := by
    intro q hq
    obtain ⟨a,b⟩ := sub q (List.mem_toFinset.mp hq)
    exact List.mem_toFinset.mpr (List.mem_filter.mpr ⟨a,decide_eq_true b⟩)
  have pre : log p (prep xs ++ prep ys) = log p (prep ys) := by
    have e : (prep xs ++ prep ys : List (Action A B R)) = prep (xs ++ ys) := by simp [prep]
    rw [e,prep_state,prep_state,List.toFinset_append,union_eq_right.mpr sub']
  have ext (u v suffix : List (Action A B R)) (h : log p u = log p v) :
      log p (u ++ suffix) = log p (v ++ suffix) := by
    unfold log at *
    rw [List.foldl_append,List.foldl_append,h]
  rw [multiPartial,multiBuild,← List.append_assoc,← List.append_assoc]
  exact ext _ _ _ (ext _ _ _ pre)

namespace Protocol
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L)
    (m : Msg F K k) (i : Block K) (J : Finset (Fin n))

def planReads (a : Hash) := PrePlan.reads a (PrePlan.plan d.shape m i J)

theorem planRetained (a b : Hash)
    (same : ∀ q, ¬PreRead.fresh a (PrePlan.plan d.shape m i J) q → b q = a q)
    (q : Key) (hq : q ∈ d.planReads m i J a) :
    q ∈ d.prefixKeys m b ∧ ¬PreRead.fresh a (PrePlan.plan d.shape m i J) q := by
  refine ⟨?_,PrePlan.reads_old _ _ _ hq⟩
  unfold planReads at hq
  rw [PrePlan.reads_eq a b _ same] at hq
  rcases PrePlan.reads_plan d.shape m i J b q hq with eq | ⟨l,_,j,eq⟩
  · exact List.mem_append.mpr (.inl (eq.symm ▸ d.init))
  · rw [eq]
    exact List.mem_append.mpr (.inr (Merkle.forest_contains d.shape m b (d.cfg b) i.2 d.height _
      (Merkle.mem_leaf d.shape m b (d.cfg b) i.2 d.height j l)))

theorem planLabel (a : Hash) (h : Spare n Word)
    (ready : (d.shape.schedule m i).ready J a) :
    PreRead.fresh a (PrePlan.plan d.shape m i J) =
        removed J ((d.shape.schedule m i).site a) ∧
    ∀ q ∈ d.planReads m i J a,
      q ∈ d.prefixKeys m (d.shape.idealAt m i J a h) ∧
        ¬removed J ((d.shape.schedule m i).site a) q := by
  have eq : PreRead.fresh a (PrePlan.plan d.shape m i J) =
      removed J ((d.shape.schedule m i).site a) := PrePlan.plan_fresh d.shape m i J a ready
  refine ⟨eq,?_⟩
  rw [← eq]
  apply d.planRetained
  intro q hq
  rw [eq] at hq
  exact keep _ _ _ _ hq

theorem planRawLog (z : PairTape R C E F K k) :
    let es := (d.replaySim z.1.1.1 z.1.1.2 (d.omitted i J z) z.1.2 z.2).2
    let pol := d.pol z.1.1.1.1.1
    log pol (prep (d.planReads z.1.1.2 i J z.1.2) ++ es) = log pol es := by
  dsimp only
  rw [replaySim_eq]
  apply extra_log
  apply d.planRetained
  intro q hq
  exact ite_eq_right hq

end Protocol
end
end R6.R3
