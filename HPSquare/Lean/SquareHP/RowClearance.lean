module

public import SquareHP.GuardSupport

/-! Bound the actual visited heights by the printed time budget,
    without imposing a new condition on the larger support sets. -/
@[expose] public section
namespace SquareHP

theorem Draw.Reads.below {c v b S} (r : Reads c v 0 b S) (e : c 0 = 0)
    {h : ℤ} (hi : (v 0).2 + c b < h) :
    Reads c v 0 b (fun p => S p ∧ p.2 < h) := by
  obtain ⟨f,a,w,i,m⟩ := r
  have z := a 0 le_rfl (Nat.zero_le _)
  rw [e] at z
  have y (t : ℕ) (u : t ≤ c b) : (f t).2 ≤ (v 0).2+t := by
    induction t with
    | zero => simp [z]
    | succ t ih =>
      have := ih (by omega)
      have := unit_cases (w t (by omega) u)
      omega
  refine ⟨f,a,w,i,fun t l u => ⟨m t l u,?_⟩⟩
  have := y t u
  omega

namespace Rails.Size.Program
variable {s : Size} (B : s.Program)

theorem ticks_zero (i : ℕ) : B.ticks i 0 = 0 := by simp [ticks]

theorem clearance : B.E < B.R := by
  have u : B.E+1 ≤ (B.E+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (by omega)
  unfold R
  omega

theorem row_clearance {i : ℕ} (hi : i ≤ 20) :
    i+B.ticks i (s.width i-1) < B.R := by
  obtain ⟨t,rfl⟩ := row_exists hi
  have a : B.rowLength t.val ≤ ∑ j ∈ Finset.range 21, B.rowLength j :=
    Finset.single_le_sum (f := B.rowLength) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr t.isLt)
  change row t.val + B.rowLength t.val < B.R
  apply lt_of_le_of_lt _ B.clearance
  have := budget (s := s)
  unfold E
  omega

end Rails.Size.Program
end SquareHP
