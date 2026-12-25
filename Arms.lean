import Mathlib.Algebra.Order.BigOperators.Expect

/-!
# R6. First-snapshot transfer and stateless two-run binding

The public table is shared. Each finite adaptive verifier tree has its random
tape fixed before execution. Single-view marginal identities refer to the
unconditioned experiments, with any consistency checks inside the events.
-/

namespace R6

open Finset
open scoped BigOperators

noncomputable section

/-- Rational indicator. -/
def armFlag (p : Prop) : ℚ := by
  classical
  exact if p then 1 else 0

private theorem flag_mono {p q : Prop} (hp : p → q) : armFlag p ≤ armFlag q := by
  by_cases a : p
  · simp [armFlag, a, hp a]
  · by_cases b : q <;> simp [armFlag, a, b]

/-- An adaptive reader. The input includes any messages fixed by the view.
The continuation may depend arbitrarily on the previous answer. -/
inductive ReaderTree (Key Answer : Type) where
  | endRun (ok : Prop)
  | ask (key : Key) (next : Answer → ReaderTree Key Answer)

namespace ReaderTree
variable {K V : Type}

def accepts (a : K → V) : ReaderTree K V → Prop
  | endRun ok => ok
  | ask k next => accepts a (next (a k))

def avoids (a : K → V) (missing : K → Prop) : ReaderTree K V → Prop
  | endRun _ => True
  | ask k next => ¬missing k ∧ avoids a missing (next (a k))

theorem replay {a b : K → V} {missing : K → Prop}
    (agree : ∀ k, ¬missing k → a k = b k) (run : ReaderTree K V)
    (safe : avoids a missing run) : accepts a run ↔ accepts b run := by
  induction run with
  | endRun => rfl
  | ask k next ih =>
    change ¬missing k ∧ avoids a missing (next (a k)) at safe
    simp only [accepts, ← agree k safe.1]
    exact ih _ safe.2

end ReaderTree

open ReaderTree

/-- All samples belong to the original joint space. The readable columns are
frozen at registration. Each member requires the key of the selected band. -/
structure SnapshotTest (mass eps : ℚ) (r T : ℕ) where
  Ω : Type
  [space : Fintype Ω]
  [inhabited : Nonempty Ω]
  Key : Type
  Answer : Type
  n : ℕ
  retained : Finset (Fin n)
  size : retained.card = r
  ideal : Ω → Key → Answer
  actual : Ω → Key → Answer
  deleted : Ω → Key → Prop
  clean : Ω → Prop
  program : Ω → ReaderTree Key Answer
  sameReads : ∀ w k, ¬deleted w k → ideal w k = actual w k
  bandKey : Ω → Fin n → Key
  erased : ∀ w, clean w → ∀ j, j ∉ retained → deleted w (bandKey w j)
  readable : Ω → Finset (Fin n)
  chain : ∀ w, clean w → ∀ j ∈ readable w, ¬deleted w (bandKey w j)
  marginal : mass = 𝔼 w, armFlag (clean w ∧ accepts (ideal w) (program w) ∧
    avoids (ideal w) (deleted w) (program w))
  security : (𝔼 w, armFlag (accepts (actual w) (program w) ∧
    (readable w).card < T)) ≤ eps

attribute [instance] SnapshotTest.space SnapshotTest.inhabited

theorem SnapshotTest.bound {mass eps : ℚ} {r T : ℕ}
    (h : SnapshotTest mass eps r T) (hr : r < T) : mass ≤ eps := by
  rw [h.marginal]
  refine le_trans ?_ h.security
  apply expect_le_expect
  intro w _
  apply flag_mono
  rintro ⟨hw, ha, hv⟩
  have sub : h.readable w ⊆ h.retained := by
    intro j hj
    exact Classical.byContradiction fun hn => h.chain w hw j hj (h.erased w hw j hn)
  exact ⟨(replay (h.sameReads w) (h.program w) hv).mp ha,
    lt_of_le_of_lt (card_le_card sub) (by rw [h.size]; exact hr)⟩

/-- Jensen for the uniform finite distribution, without conditioning on acceptance. -/
theorem meanSquareArm {H : Type} [Fintype H] [Nonempty H] (q : H → ℚ) :
    (𝔼 h, q h)^2 ≤ 𝔼 h, (q h)^2 := by
  simpa using expect_mul_sq_le_sq_mul_sq univ q (fun _ => 1)

/-- Independent arms conditional on the shared state and point.
They need not be independent unconditionally. -/
theorem conditionalSquare {H U W : Type}
    [Fintype H] [Nonempty H] [Fintype U] [Nonempty U] [Fintype W]
    (G : H → U → W → Prop) :
    (𝔼 h, 𝔼 u, 𝔼 w, armFlag (G h u w)) ^ 2 ≤
    𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v, armFlag (G h u w ∧ G h u v) := by
  refine (meanSquareArm _).trans ?_
  apply expect_le_expect
  intro h _
  refine (meanSquareArm _).trans ?_
  apply expect_le_expect
  intro u _
  rw [sq, Fintype.expect_mul_expect]
  apply expect_le_expect
  intro w _
  apply expect_le_expect
  intro v _
  by_cases a : G h u w <;> by_cases b : G h u v <;> simp [armFlag, a, b]

/-- A finite stateless binding experiment at one fixed choice of retained columns.
H is the shared state before the public point U. W codes an independent fiber
sample and private tape for either arm. Z is the unpacked message. The output
depends only on the message and point. Collision hypotheses are counting facts
on unconditioned fibers and points, not on accepting transcripts. -/
structure BindingTest (mass eps same point : ℚ) where
  H : Type
  U : Type
  W : Type
  Z : Type
  Y : Type
  Key : Type
  Answer : Type
  [shared : Fintype H]
  [points : Fintype U]
  [tapes : Fintype W]
  [sharedNE : Nonempty H]
  [pointsNE : Nonempty U]
  [tapesNE : Nonempty W]
  sample : H → W → Z
  eval : Z → U → Y
  actual : H → Key → Answer
  ideal : H → W → Key → Answer
  missing : H → W → Key → Prop
  sameReads : ∀ h w k, ¬missing h w k → ideal h w k = actual h k
  clean : H → W → Prop
  program : H → U → W → ReaderTree Key Answer
  marginal : mass = 𝔼 h, 𝔼 u, 𝔼 w, armFlag (clean h w ∧
    accepts (ideal h w) (program h u w) ∧ avoids (ideal h w) (missing h w) (program h u w))
  security : (𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v, armFlag (accepts (actual h) (program h u w) ∧
    accepts (actual h) (program h u v) ∧ eval (sample h w) u ≠ eval (sample h v) u)) ≤ eps
  fiber : ∀ h w, (𝔼 v, armFlag (sample h w = sample h v)) ≤ same
  distinguish : ∀ h w v, sample h w ≠ sample h v →
    (𝔼 u, armFlag (eval (sample h w) u = eval (sample h v) u)) ≤ point
  point_nonneg : 0 ≤ point

attribute [instance] BindingTest.shared BindingTest.points BindingTest.tapes
  BindingTest.sharedNE BindingTest.pointsNE BindingTest.tapesNE

namespace BindingTest
variable {mass eps same point : ℚ} (d : BindingTest mass eps same point)

def good (h : d.H) (u : d.U) (w : d.W) : Prop :=
  d.clean h w ∧ accepts (d.ideal h w) (d.program h u w) ∧
    avoids (d.ideal h w) (d.missing h w) (d.program h u w)

def conflict (h : d.H) (u : d.U) (w v : d.W) : Prop :=
  accepts (d.actual h) (d.program h u w) ∧ accepts (d.actual h) (d.program h u v) ∧
    d.eval (d.sample h w) u ≠ d.eval (d.sample h v) u

def coincides (h : d.H) (u : d.U) (w v : d.W) : Prop :=
  d.eval (d.sample h w) u = d.eval (d.sample h v) u

theorem accepted {h : d.H} {u : d.U} {w : d.W} (ok : d.good h u w) :
    accepts (d.actual h) (d.program h u w) :=
  (replay (d.sameReads h w) _ ok.2.2).mp ok.2.1

theorem splitPair (h : d.H) (u : d.U) (w v : d.W) :
    armFlag (d.good h u w ∧ d.good h u v) ≤
      armFlag (d.conflict h u w v) + armFlag (d.coincides h u w v) := by
  by_cases c : d.coincides h u w v
  · have nc : ¬d.conflict h u w v := fun e => e.2.2 c
    rw [show armFlag (d.conflict h u w v) = 0 from by simp [armFlag, nc], zero_add]
    exact flag_mono (fun _ => c)
  · rw [show armFlag (d.coincides h u w v) = 0 from by simp [armFlag, c], add_zero]
    exact flag_mono (fun p => ⟨d.accepted p.1, d.accepted p.2, c⟩)

/-- The point is averaged outside the two samples. Reorder all three draws
before using the point count. No acceptance event appears here. -/
theorem coincidenceBound (h : d.H) :
    (𝔼 u, 𝔼 w, 𝔼 v, armFlag (d.coincides h u w v)) ≤ same + point := by
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro w _
  rw [expect_comm]
  calc
    _ ≤ 𝔼 v, (armFlag (d.sample h w = d.sample h v) + point) := by
      apply expect_le_expect
      intro v _
      by_cases e : d.sample h w = d.sample h v
      · simp only [coincides, e, armFlag, ite_true, Fintype.expect_const]
        exact le_add_of_nonneg_right d.point_nonneg
      · rw [show armFlag (d.sample h w = d.sample h v) = 0 from by simp [armFlag, e], zero_add]
        exact d.distinguish h w v e
    _ ≤ _ := by
      rw [expect_add_distrib, Fintype.expect_const]
      exact add_le_add_left (d.fiber h w) _

include d in
theorem bound : mass ^ 2 ≤ eps + same + point := by
  have he : mass = 𝔼 h, 𝔼 u, 𝔼 w, armFlag (d.good h u w) := d.marginal
  rw [he, add_assoc]
  refine (conditionalSquare d.good).trans ?_
  calc
    _ ≤ 𝔼 h, 𝔼 u, 𝔼 w, 𝔼 v,
        (armFlag (d.conflict h u w v) + armFlag (d.coincides h u w v)) := by
      apply expect_le_expect
      intro h _
      apply expect_le_expect
      intro u _
      apply expect_le_expect
      intro w _
      exact expect_le_expect fun v _ => d.splitPair h u w v
    _ ≤ _ := by
      simp only [expect_add_distrib]
      exact add_le_add d.security (expect_le univ_nonempty fun h _ => d.coincidenceBound h)

end BindingTest

end
end R6