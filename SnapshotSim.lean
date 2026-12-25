import LedgerCount
import Registration
import ByLabel

/-!
# Frozen snapshot and simulation budget

A complete, collision-free log supplies all true paths, even when it is
the concatenation of many trees. Dropping one band's keys outside J
can leave readable only columns of J. No injectivity is needed for
the partial table on the erased coordinates.
-/

namespace R6.R3
open Finset FrozenLog
open scoped Classical
noncomputable section

variable {E R : Type}

theorem snapRead_subset {F : Type} [Field F] {n K k : ℕ} [NeZero n]
    (d : Shape F n) (x : Msg F K k) (a : Hash) (cfg : Merkle.Params) (r : Fin K)
    (height : ℕ) (h : n = 2^height) (ks : List Key)
    (incl : ∀ q ∈ Merkle.keys d x a cfg r height, q ∈ ks)
    (pol : Policy Key E R) (rs : List R) (reg : R) (hr : reg ∈ rs)
    (tail : List (Action Key E R)) (b : Fin 4) (J : Finset (Fin n)) (actual : Hash)
    (single : ∀ q l, q ∈ ks → l ∈ ks → a q = a l → q = l)
    (same : ∀ q, ¬removed J (fun j => d.addr x a b (r,j)) q → actual q = a q) :
    snapRead pol (multiPartial ks (removed J (fun j => d.addr x a b (r,j))) rs tail)
      reg actual (Merkle.root d x a cfg r height) (Merkle.route height) ⊆ J := by
  rw [snapRead_eq pol _ _ _ _ _ hr]
  intro j hj
  obtain ⟨zs, hz, hit⟩ := Merkle.trueTrace d x a cfg r height h ks incl b j
  obtain ⟨ys, hy⟩ := (mem_filter.mp hj).2
  by_contra out
  exact (matchPath single (fun q hq => (same q hq).symm) hz hy).2 _ hit ⟨j,out,rfl⟩

variable {K : Type} [Fintype R] (p : Policy K E R)

/-- An explicit submission remains registered even when the slot was
already occupied by an earlier external submission or a permutation edge. -/
theorem submitted_mem (es : List (Action K E R)) (r : R) (hr : .submit r ∈ es) :
    r ∈ directory (log p es) := by
  obtain ⟨before,after,rfl⟩ := List.append_of_mem hr
  cases old : (log p before).snap r with
  | none => simp [directory, first_submit p before r old after]
  | some S => simp [directory, persist p old (.submit r :: after)]

theorem multi_two_directory (xs ys : List K) (d f : K → Prop) (rs ss : List R)
    (us vs : List (Action K E R)) {t : ℕ}
    (hx : cost p (multiBuild xs rs us) ≤ t) (hy : cost p (multiBuild ys ss vs) ≤ t) :
    cost p (multiPartial xs d rs us ++ multiPartial ys f ss vs) ≤ 2*t ∧
    ∀ r ∈ rs ++ ss, r ∈ directory (log p
       (multiPartial xs d rs us ++ multiPartial ys f ss vs)) := by
  refine ⟨multi_two_le p xs ys d f rs ss us vs hx hy, ?_⟩
  intro r hr
  apply submitted_mem
  rcases List.mem_append.mp hr with hl | hr
  · exact List.mem_append.mpr (.inl (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,hl,rfl⟩))))))
  · exact List.mem_append.mpr (.inr (List.mem_append.mpr (.inl
      (List.mem_append.mpr (.inr (List.mem_map.mpr ⟨r,hr,rfl⟩))))))

end
end R6.R3
