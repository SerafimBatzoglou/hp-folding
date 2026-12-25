module

public import SquareFold.FinalGrid

/-! Transfer a joint bound from a translated wheel to any
two distinct slots of the original wheel. -/
@[expose] public section
namespace SquareFold.Mixed
open SquareHP
open Sites (Board)
variable {w : Word} {b : Board w} {S : Finset ℤ} {x v : ℕ → ℤ} {f : ℕ → Bool}
  {a n i j k r z e : ℕ} {W : ℤ} {X Y : ℕ → ℕ}

theorem peak_mod (h : Wheel X Y n a) (pos : 0 < n) (i : ℕ) :
    peak X Y i = peak X Y (i%n) := by
  by_cases lt : i < n
  · rw [Nat.mod_eq_of_lt lt]
  have u : i-n < i := by omega
  have d : peak X Y (i-n+n) = peak X Y (i-n) := by
    rw [peak,Nat.add_right_comm,(h.period (i-n+1)).1,(h.period (i-n)).2,
      Nat.add_sub_add_right]
    rfl
  rw [Nat.sub_add_cancel (by omega)] at d
  rw [d,peak_mod h pos (i-n),← Nat.add_mod_right (i-n) n,Nat.sub_add_cancel (by omega)]
termination_by i

theorem rotate_rank (r : ℕ) (hi : i < n) : ∃ t, t < n ∧ (r+t)%n = i := by
  have z := Nat.mod_lt r (show 0 < n by omega)
  by_cases l : r%n ≤ i
  · refine ⟨i-r%n,by omega,?_⟩
    rw [← Nat.mod_add_mod,Nat.add_sub_of_le l,Nat.mod_eq_of_lt hi]
  refine ⟨n+i-r%n,by omega,?_⟩
  rw [← Nat.mod_add_mod,Nat.add_sub_of_le (by omega),Nat.add_mod_left,Nat.mod_eq_of_lt hi]

namespace Rows
variable (p : Rows b S a n x v f)
include p

theorem joint_bound (low : Low b W) (len : k ≤ 16) (cost : 2*W+S.card ≤ 4*(k:ℤ))
    (grid : JointGrid n a k e z) (free : Clear x v r (r+e)) (hi : i < n) (hj : j < n) :
    peak p.X p.Y i ≤ z ∧ (i ≠ j → peak p.X p.Y i + peak p.X p.Y j ≤ z) := by
  obtain ⟨t,ht,et⟩ := rotate_rank r hi
  obtain ⟨u,hu,eu⟩ := rotate_rank r hj
  have m (l : ℕ) : peak (p.offset r).X (p.offset r).Y l = peak p.X p.Y ((r+l)%n) := by
    change p.X (r+(l+1))-p.Y (r+l) = _
    rw [← Nat.add_assoc]
    exact peak_mod p.wheel (by omega) (r+l)
  have bound := grid.pair (p.offset r).wheel ((p.offset r).no_routes low len cost)
    (p.inside free le_rfl le_rfl) ht hu
  rw [m,m,et,eu] at bound
  exact ⟨bound.1,fun h => bound.2 (fun eq => h (by rw [← et,← eu,eq]))⟩

end Rows
end SquareFold.Mixed
