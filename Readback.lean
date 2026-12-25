import Site

set_option exponentiation.threshold 2048
namespace R6.R3
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section

def visits (a : Hash) : ReaderTree Key Word → List Key
  | .endRun _ => []
  | .ask q rest => q :: visits a (rest (a q))

theorem avoids_iff (a : Hash) (f : Key → Prop) (r : ReaderTree Key Word) :
    avoids a f r ↔ ∀ q ∈ visits a r, ¬f q := by
  induction r with
  | endRun => simp [avoids,visits]
  | ask q rest ih => simp [avoids,visits,ih]

theorem sameVisits {a b : Hash} {f : Key → Prop} (eq : ∀ q, ¬f q → a q = b q)
    (r : ReaderTree Key Word) (ok : avoids a f r) : visits a r = visits b r := by
  induction r with
  | endRun => rfl
  | ask q rest ih =>
    rw [avoids] at ok
    simp only [visits,← eq q ok.1,ih _ ok.2]

variable {n K k V p L : ℕ} {R E F : Type} [Field F]
namespace Shape
variable (d : Shape F n)

def physical (d : Shape F n) : (Word × (Fin 16 → F)) ↪ Key where
  toFun z := (z.1,d.pack z.2)
  inj' := fun _ _ eq => Prod.ext (congrArg (fun z : Key => z.1) eq)
    (d.pack.injective (congrArg (fun z : Key => z.2) eq))

def decode (q : Key) := if h : ∃ v, d.physical v = q then some h.choose else none

omit [Field F] in
theorem decode_iff (q : Key) (z : Word × (Fin 16 → F)) :
    d.decode q = some z ↔ q = d.physical z := by
  unfold decode
  split
  · next h =>
    rw [Option.some.injEq]
    exact ⟨fun e => h.choose_spec.symm.trans (congrArg _ e),
      fun e => d.physical.injective (h.choose_spec.trans e)⟩
  · next h =>
    simp only [reduceCtorEq,false_iff]
    exact fun e => h ⟨z,e.symm⟩

def slots (V : ℕ) (qs : List Key) (u : Fin V) :=
  (qs.toFinset.toList[u.val]?).bind d.decode

omit [Field F] in
theorem slots_iff (qs : List Key) (len : qs.toFinset.card ≤ V)
    (v : Word × (Fin 16 → F)) :
    (∃ u : Fin V, d.slots V qs u = some v) ↔ d.physical v ∈ qs := by
  constructor
  · rintro ⟨u,hu⟩
    obtain ⟨q,hq,eq⟩ := Option.bind_eq_some_iff.mp hu
    rw [d.decode_iff] at eq
    subst q
    simpa using List.mem_of_getElem? hq
  · intro h
    have h' : d.physical v ∈ qs.toFinset.toList := by simpa using h
    obtain ⟨i,hi,eq⟩ := List.mem_iff_getElem.mp h'
    have hv := lt_of_lt_of_le hi (by simpa using len :
      qs.toFinset.toList.length ≤ V)
    refine ⟨⟨i,hv⟩,Option.bind_eq_some_iff.mpr ⟨d.physical v,?_,(d.decode_iff _ _).mpr rfl⟩⟩
    exact List.getElem?_eq_getElem hi |>.trans (congrArg some eq)

end Shape

/-- A verifier only sees its coins, public input, and proof. All its interactive
compression reads are replayed in order; malformed blocks are inactive. -/
structure Driver (R E F : Type) [Field F] (p K n k V L : ℕ) where
  small : p ≤ 2^31
  shape : Shape F n
  data : World R E F K k → Input K p L
  reader : R → Pt E → Input K p L → ReaderTree Key Word
  regular : World R E F K k → Prop

namespace Driver
variable (d : Driver R E F p K n k V L)

def prog (w : World R E F K k) := d.reader w.1.1.1 w.1.1.2 (d.data w)
def batch : Batch (Tape R E) F p K n k V L where
  small := d.small
  points := d.shape.α
  injective := d.shape.inj
  oracle t := d.shape.table t.2
  data := d.data
  reads t input := d.shape.slots V (visits t.2 (d.reader t.1.1 t.1.2 input))
  accepts t input :=
    accepts t.2 (d.reader t.1.1 t.1.2 input) ∧
      (visits t.2 (d.reader t.1.1 t.1.2 input)).toFinset.card ≤ V
  regular w := d.regular w ∧ ∀ b c, d.shape.addr w.2 w.1.2 b c ≠ d.shape.setup

def site (w : World R E F K k) (i : Block K) (j : Fin n) :=
  d.shape.addr w.2 w.1.2 i.1 (i.2,j)

theorem accessed (w : World R E F K k) (i : Block K) (j : Fin n)
    (ok : d.batch.run.accept w) :
    j ∈ d.batch.run.access i w ↔ d.site w i j ∈ visits w.1.2 (d.prog w) := by
  rw [Batch.access_iff]
  exact d.shape.slots_iff _ ok.2 _

theorem avoidsMissing (w : World R E F K k) (i : Block K) (J : Finset (Fin n))
    (ok : d.batch.run.accept w) :
    d.batch.run.access i w ⊆ J ↔
      avoids w.1.2 (removed J (d.site w i)) (d.prog w) := by
  rw [avoids_iff]
  constructor
  · rintro sub q hq ⟨j,hj,rfl⟩
    exact hj (sub ((d.accessed w i j ok).mpr hq))
  · intro av j hj
    exact Classical.byContradiction fun neg =>
      av _ ((d.accessed w i j ok).mp hj) ⟨j,neg,rfl⟩

theorem ready (w : World R E F K k) (i : Block K) (J : Finset (Fin n))
    (ok : d.batch.run.separated w) : (d.shape.schedule w.2 i).ready J w.1.2 :=
  d.shape.isReady w.2 i J w.1.2 (d.shape.addr_inj w.2 ok.2) ok.1.2

end Driver
end
end R6.R3

