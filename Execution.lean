import Readback
import ForestRegular
import SameLeaves
import Reorder
import ActualArm

/-! A typed first-batch execution. The builder and the verifier do not get the
compression function as a value. The only way to obtain a new output after
registration is a charged read. The setup and the forest are paid first. -/
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
namespace R6.R3
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section

abbrev Edge := Fin (2^1600)
abbrev Event := Action Key Edge Word
abbrev Rules := Policy Key Edge Word

inductive Builder (L : ℕ)
  | done : Script L → Builder L
  | ask : Key → (Word → Builder L) → Builder L
  | forward : Edge → (Edge → Builder L) → Builder L
  | inverse : Edge → (Edge → Builder L) → Builder L
  | submit : Word → Builder L → Builder L
  | abandon : Builder L → Builder L

def prepend {L : ℕ} (e : Event) (v : Script L × List Event) := (v.1,e :: v.2)
def buildRun {L : ℕ} (p : Rules) (a : Hash) : Builder L → Script L × List Event
  | .done s => (s,[])
  | .ask q f => prepend (.compress q) (buildRun p a (f (a q)))
  | .forward q f => prepend (.forward q) (buildRun p a (f (p.perm q)))
  | .inverse q f => prepend (.inverse q) (buildRun p a (f (p.perm.symm q)))
  | .submit z f => prepend (.submit z) (buildRun p a f)
  | .abandon f => prepend .abandon (buildRun p a f)

abbrev BlocksOf (F : Type) (k : ℕ) := Fin 4 → OneBand F k
abbrev View (R C E F : Type) (K k : ℕ) := World (R × C) E F K k
structure Protocol (R C E F : Type) [Field E] [Field F] (p K n k V L : ℕ) where
  small : p ≤ 2^31
  shape : Shape F n
  height : ℕ
  exactHeight : n = 2^height
  setup : List Key
  init : shape.setup ∈ setup
  params : (↥setup.toFinset → Word) → Merkle.Params
  pol : R → Rules
  anchor : R → Fin K → Word → BlocksOf F k →+ (Fin 12 → F)
  encode : BlocksOf F k ↪ ((Fin 20 → Bool) → E)
  wire : ((Fin 12 → F) × E) ↪ (Fin 18 → Fin p)
  prover : R → Pt E → Msg F K k → Public K p → List (Key × Word) → Builder L
  verify : R → C → Pt E → Input K p L → ReaderTree Key Word

namespace Protocol
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
  (d : Protocol R C E F p K n k V L)
def cfg (a : Hash) := d.params (fun q => a q.val)
def prefixKeys (m : Msg F K k) (a : Hash) :=
  d.setup ++ Merkle.forest d.shape m a (d.cfg a) d.height
def dig (m : Msg F K k) (a : Hash) (j : Fin K) :=
  Merkle.root d.shape m a (d.cfg a) j d.height
def regs (m : Msg F K k) (a : Hash) := (List.finRange K).map (d.dig m a)
def rows (m : Msg F K k) (j : Fin K) : BlocksOf F k := fun b => bandAt m (b,j)
def comm (r : R) (m : Msg F K k) (a : Hash) (j : Fin K) :=
  (d.dig m a j, d.anchor r j (d.dig m a j) (rows m j))
def answer (m : Msg F K k) (u : Pt E) (j : Fin K) := Point.mle 20 (d.encode (rows m j)) u
def publicData (w : View R C E F K k) : Public K p :=
  fun j => (d.dig w.2 w.1.2 j, d.wire ((d.comm w.1.1.1.1 w.2 w.1.2 j).2,
    d.answer w.2 w.1.1.2 j))
def built (w : View R C E F K k) :=
  buildRun (d.pol w.1.1.1.1) w.1.2 (d.prover w.1.1.1.1 w.1.1.2 w.2
    (d.publicData w) ((d.prefixKeys w.2 w.1.2).map fun q => (q,w.1.2 q)))
def driver : Driver (R × C) E F p K n k V L where
  small := d.small
  shape := d.shape
  data w := (d.publicData w,(d.built w).1)
  reader t := d.verify t.1 t.2
  regular w := ForestRegular d.shape d.setup d.cfg d.height w.2 w.1.2
def paid (w : View R C E F K k) :=
  multiBuild (d.prefixKeys w.2 w.1.2) (d.regs w.2 w.1.2)
    ((d.built w).2 ++ prep (visits w.1.2 (d.driver.prog w)))
def honest : Standard (Tape (R × C) E) Word d.shape.α d.shape.inj K k V L :=
  { d.driver.batch.run with
    accept := fun w => accepts w.1.2 (d.driver.prog w) ∧ cost (d.pol w.1.1.1.1) (d.paid w) ≤ V}

theorem budgetReads (w : View R C E F K k) (ok : d.honest.accept w) :
    d.driver.batch.run.accept w := by
  refine ⟨ok.1,?_⟩
  have hb := ok.2
  unfold paid multiBuild at hb
  have hv := verified_reads (d.pol w.1.1.1.1)
    ((prep (d.prefixKeys w.2 w.1.2) ++ (d.regs w.2 w.1.2).map Action.submit) ++
      (d.built w).2) [] (visits w.1.2 (d.driver.prog w)) (t := V)
      (by simpa only [List.append_nil,List.append_assoc] using hb)
  apply le_trans _ hv
  apply card_le_card
  intro q hq
  exact (@List.mem_toFinset Key (fun _ _ => Classical.propDecidable _) _ _).mpr
    (List.mem_toFinset.mp hq)

theorem prefixSize (m : Msg F K k) (a : Hash) :
    (d.prefixKeys m a).length = d.setup.length + K*(5*n+1) := by
  rw [prefixKeys,List.length_append,Merkle.forest_size _ _ _ _ _ d.exactHeight]
theorem member (m : Msg F K k) (a : Hash) (j : Fin K) : d.dig m a j ∈ d.regs m a :=
  List.mem_map.mpr ⟨j,by simp,rfl⟩

end Protocol
end
end R6.R3