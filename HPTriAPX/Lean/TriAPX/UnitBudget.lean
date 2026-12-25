module
public import TriAPX.NetClock

/-! Length bounds for the two completed units. The local subword
has the same length at all allowed shifts. -/
@[expose] public section
namespace TriAPX.Slots.Outer
variable {k i : ℕ} {T l r : ℤ} (A : Outer k T)
local notation "J" => spanBudget k T
local notation "K" => A.S.K
local notation "R" => A.S.R

theorem outside (p : 0 ≤ l) (q : 0 ≤ r) (left : l ≤ 2*K) (right : r ≤ 2*K) :
    0 ≤ (A.draw p q).len - A.inset.path.len - A.S.boundary.len ∧
    (A.draw p q).len - A.inset.path.len - A.S.boundary.len < (8*(k : ℤ))*J + 5*K := by
  have := A.core_net
  have := A.scale
  have := A.S.gap
  have := A.extremes
  have := A.budget_pos
  rw [A.draw_length]
  omega

theorem elapsed_covers (a : 0 < i) (b : i < 8*k) : (A.cut i a b).len+4 ≤ A.elapsed i a b := by
  have := (A.rack.unit (i-1) (by omega)).margin_pos (rear k (i-1)) true
  have := (A.rack.unit i b).margin_pos (rear k i) false
  rw [A.elapsed_eq]
  omega

theorem frame_budget :
    A.framePath.len - A.elapsed (6*k) (by have := A.live; omega) A.postG -
    A.elapsed (7*k) (by have := A.live; omega) A.later + 2*K < (8*(k : ℤ))*J + 7*K := by
  have := A.live
  have := A.scale
  have := A.S.down
  have g := A.elapsed_covers (by omega) A.postG
  have t := A.elapsed_covers (by omega) A.later
  rw [A.cutG] at g
  rw [A.cutL] at t
  unfold framePath
  have s := A.outside (l := K) (r := K+25*J) A.S.down.le (by omega) (by omega) (by omega)
  omega

theorem slide_length (B : Outer k T) (same : A.rack = B.rack) (radius : R = B.S.R) :
    A.slide.len = B.slide.len := by
  unfold slide
  rw [A.draw_length,B.draw_length,A.core_length B same radius,A.scale,B.scale]

theorem long_sum :
    3*R^2+2*R+2*K < A.inset.path.len+A.S.boundary.len ∧
    A.inset.path.len+A.S.boundary.len ≤ 3*R^2+2*R+4*K := by
  rw [A.inset.length,A.S.length]
  have := A.inset.left
  have := A.inset.gap
  have := A.inset.right
  have := A.thin
  have := A.scale
  have := A.S.gap
  omega

variable (B : Outer 1 T)

theorem slide_net :
    0 ≤ B.slide.len - B.inset.path.len - B.S.boundary.len ∧
    B.slide.len - B.inset.path.len - B.S.boundary.len < 6*B.S.K := by
  have h := B.S.down
  have := B.scale
  have g := B.outside (l := 2*B.S.K) (r := 2*B.S.K) (by omega) (by omega) le_rfl le_rfl
  push_cast at g
  unfold slide
  omega

theorem slide_size (large : B.S.K ≤ B.S.R) :
    2*B.S.R^2 < B.slide.len ∧ B.slide.len < 4*B.S.R^2 := by
  have := B.slide_net
  have := B.long_sum
  have := B.scale
  have := B.budget_pos
  have m : 12*B.S.R ≤ B.S.R^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  omega

end TriAPX.Slots.Outer
