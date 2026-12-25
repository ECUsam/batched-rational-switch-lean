import LedgerCount

namespace R6.R3
open scoped Classical
noncomputable section

variable {F : Type} [Field F] {K n k : ℕ} [NeZero n]

/-- No ambiguous compression output on the paid prefix, and no physical
leaf query reused by initialization or by any of the upper calls. -/
def ForestRegular (d : Shape F n) (setup : List Key) (cfg : Hash → Merkle.Params)
    (height : ℕ) (x : Msg F K k) (a : Hash) : Prop :=
  (∀ q ∈ setup ++ Merkle.forest d x a (cfg a) height,
    ∀ t ∈ setup ++ Merkle.forest d x a (cfg a) height, a q = a t → q = t) ∧
  (∀ b c, d.addr x a b c ∉ setup) ∧
  (∀ b c r, d.addr x a b c ∉ Merkle.upper d x a (cfg a) r height)

end
end R6.R3