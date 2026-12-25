import BudgetSim
/-!
# Coupled script execution and the paid public log

The replay interface takes the public and private tables separately.
The original tape supplies only its public randomness and message;
the old compression component of the view is completely ignored.
-/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
namespace R6.R3
open Finset ReaderTree
open scoped Classical
noncomputable section

def maskedReads (actual replies : Hash) (del : Key → Prop) :
    List Key → List (Key × Word) × List Event
  | [] => ([],[])
  | q :: qs =>
    let u := maskedReads actual replies del qs
    if del q then ((q,replies q) :: u.1,u.2)
    else ((q,actual q) :: u.1,.compress q :: u.2)

theorem maskedReads_eq (actual replies : Hash) (del : Key → Prop) (qs : List Key) :
    maskedReads actual replies del qs =
      (qs.map (fun q => (q,localResponses actual replies del q)),
        prep (qs.filter fun q => decide (¬del q))) := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    by_cases h : del q <;> simp [maskedReads,ih,prep,localResponses,h]

namespace Protocol
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
    (d : Protocol R C E F p K n k V L)

/-- The simulator has no access to the original ideal table. Its parameters
are just the external coins, message, private replies and actual table. -/
def replaySim (coins : (R × C) × Pt E) (m : Msg F K k) (del : Key → Prop)
    (actual replies : Hash) : Script L × List Event :=
  let a := localResponses actual replies del
  let prefixLog := maskedReads actual replies del (d.prefixKeys m a)
  let pub := d.publicData ((coins,a),m)
  let b := runMasked (d.pol coins.1.1) actual replies del
    (d.prover coins.1.1 coins.2 m pub prefixLog.1)
  let v := d.verify coins.1.1 coins.1.2 coins.2 (pub,b.1)
  (b.1,prefixLog.2 ++ (d.regs m a).map Action.submit ++
    (b.2 ++ prep (visits actual v)))

theorem replaySim_eq (coins : (R × C) × Pt E) (m : Msg F K k) (del : Key → Prop)
    (actual replies : Hash) :
    let w : View R C E F K k := ((coins,localResponses actual replies del),m)
    d.replaySim coins m del actual replies =
      ((d.built w).1,d.simulated w del actual) := by
  simp only [replaySim,maskedReads_eq,runMasked_eq]
  rfl

theorem simReplay (w : View R C E F K k) (del : Key → Prop) (actual replies : Hash)
    (hm : localResponses actual replies del = w.1.2) :
    d.replaySim w.1.1 w.2 del actual replies = ((d.built w).1,d.simulated w del actual) := by
  have eq := d.replaySim_eq w.1.1 w.2 del actual replies
  dsimp only at eq
  rw [hm] at eq
  exact eq

theorem simAvoid (w : View R C E F K k) (del : Key → Prop) (actual : Hash)
    (hv : avoids actual del (d.driver.prog w)) (q : Key) (hq : del q) :
    .compress q ∉ d.simulated w del actual := by
  intro h
  rcases List.mem_append.mp h with ha | hb
  · rcases List.mem_append.mp ha with prepMem | submitMem
    · obtain ⟨k,hk,eq⟩ := List.mem_map.mp prepMem
      cases eq
      exact of_decide_eq_true (List.mem_filter.mp hk).2 hq
    · obtain ⟨_,_,eq⟩ := List.mem_map.mp submitMem
      cases eq
  · rcases List.mem_append.mp hb with paid | v
    · have keep := (List.mem_filter.mp paid).2
      simp [logKeep,hq] at keep
    · obtain ⟨k,hk,eq⟩ := List.mem_map.mp v
      cases eq
      exact (avoids_iff _ _ _).mp hv _ hk hq

end Protocol
end
end R6.R3
