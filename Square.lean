import PairPlan
set_option exponentiation.threshold 2048
set_option synthInstance.maxSize 768
set_option maxHeartbeats 1200000
namespace R6.R3.Protocol
open Finset ReaderTree FrozenLog
open scoped Classical BigOperators
noncomputable section
variable {R C E F : Type} [Field E] [Field F] {p K n k V L : ℕ} [NeZero n]
  (d : Protocol R C E F p K n k V L)
  (i : Block K) (J : Finset (Fin n))
variable [Fintype R] [Fintype C] [Fintype E] [Fintype F] [Nonempty R] [Nonempty C]
def probability (v : Shared R F n k i) : ℚ :=
  𝔼 x, 𝔼 u, 𝔼 c, armFlag (d.runArm i J v x u c)
def riskAt (v : Shared R F n k i) : ℚ :=
  𝔼 x, 𝔼 y ∈ actualFiber d.shape.α J i (d.roots i J v) (d.anchor v.1.1) x,
    𝔼 u, 𝔼 c, 𝔼 b, armFlag (d.paidPaired i J v x y u c b)
def bindingRisk := 𝔼 v, d.riskAt i J v

omit [Fintype R] [Nonempty R] in
theorem conditional (hf : Fintype.card F = p) (gap : J.card + 2 = k)
    (he : Fintype.card E = p^6) (v : Shared R F n k i) :
    (d.probability i J v)^2 ≤ d.riskAt i J v + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  refine (coinsArm d.shape.α J i (d.roots i J v) (d.eligible i J v) (d.anchor v.1.1)
    (d.sameRoots i J v) (d.runArm i J v) (fun _ u c h => ⟨u,c,h⟩)
    (d.message i v) (injectEncode i v.2 d.encode) hf gap he).trans ?_
  refine add_le_add (add_le_add ?_ le_rfl) le_rfl
  exact expect_le_expect fun x _ => expect_le_expect fun y mem =>
    expect_le_expect fun u _ => expect_le_expect fun c _ => expect_le_expect fun b _ =>
      monotone fun ok => (d.paidPaired_iff i J v x y u c b).mpr
        ⟨⟨ok.1.1,ok.2.1.1⟩,d.pairWitness i J v x y mem u c b ok⟩

omit [Nonempty R] [Nonempty C] in
theorem commonMass :
    hitMass d.honest.good d.honest.access i J ≤ 𝔼 v, d.probability i J v :=
  (d.marginal i J).trans_eq (reorderCoins i
    (fun r c a h m u => armFlag (d.pass i J ((((r,c),u),a),m) h)))

theorem square (hf : Fintype.card F = p) (gap : J.card + 2 = k)
    (he : Fintype.card E = p^6) :
    (hitMass d.honest.good d.honest.access i J)^2 ≤
      d.bindingRisk i J + 1/(p:ℚ)^20 + 20/(p:ℚ)^6 := by
  have h : 0 ≤ hitMass d.honest.good d.honest.access i J := by
    apply expect_nonneg
    intro w _
    split <;> simp
  refine (pow_le_pow_left₀ h (d.commonMass i J) 2).trans ((meanSquareArm _).trans ?_)
  have h' := expect_le_expect (s := univ) fun v _ => d.conditional i J hf gap he v
  rw [expect_add_distrib,expect_add_distrib,Fintype.expect_const,Fintype.expect_const] at h'
  exact h'

end
end R6.R3.Protocol