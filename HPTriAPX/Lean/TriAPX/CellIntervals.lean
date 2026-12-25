module
public import TriAPX.LaneClock

/-! The nominal interval between the ports of a test lies strictly
inside the row. Different grid cells have a strict time gap. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Lane
variable {P : Dimensions} (r : Lane P)

theorem outerFeet : r.left < -20*P.M ∧ P.Z+20*P.M < r.right := by
  have l : 30*P.M ≤ P.reach false (r.ix false) :=
    (P.limits false (r.range false).1 (r.range false).2).1
  have u : 30*P.M ≤ P.reach true (r.ix true) :=
    (P.limits true (r.range true).1 (r.range true).2).1
  have h : P.N ≤ r.ix true := (r.range true).1
  have t := r.feet
  simp only [abs_le,x,relative,Bool.false_eq_true,ite_false,ite_true,not_lt.mpr h] at t
  have := P.room
  have := P.buffer
  omega

private theorem margins {M T i b step cells left right e j budget Z : ℤ}
    (size : 10 ≤ M) (w : 0 < e) (p : 10000*e ≤ M) (grid : M = 100*step)
    (last : (cells+1)*step = Z) (valid : 1 ≤ j ∧ j ≤ cells)
    (feet : left < -20*M ∧ Z+20*M < right) (high : 0 ≤ b)
    (depth : 0 ≤ (20+i)*T) (extra : 0 ≤ budget) :
    0 < cellTime M T i b step left 0 j-e ∧
    cellTime M T i b step left 0 j-e+2*e < rowLength M T i b cells left right budget 0 := by
  have z := mul_nonneg (show 0 ≤ j by omega) (show 0 ≤ step by omega)
  have v := mul_le_mul_of_nonneg_right (show j ≤ cells+1 by omega) (show 0 ≤ step by omega)
  have y := mul_nonneg (show 0 ≤ 2*j-1 by omega) high
  have g := mul_le_mul_of_nonneg_right (show 2*j-1 ≤ 2*cells by omega) high
  have := mul_nonneg extra (show 0 ≤ M by omega)
  have := mul_nonneg (show 0 ≤ 200*budget by omega) high
  simp only [cellTime,rowLength,approachExtra,zero_mul,sub_zero]
  omega

theorem cellFits {j : ℤ} (h : 1 ≤ j ∧ j ≤ P.cells) :
    0 < r.cell j ∧ r.cell j+2*P.port < r.duration := by
  have := P.room
  have := P.buffer
  have := r.valid
  have := r.allowed
  exact margins (by omega) P.terminal.1 P.room.2.2.2 P.grid.1 P.cellCount.2.2 h
    r.outerFeet (P.liftBound (by omega)).1 (mul_nonneg (by omega) (by omega)) (by omega)

theorem durationPos : 0 < r.duration := by
  have t := r.cellFits (j := 1) ⟨le_rfl,by unfold cells; omega⟩
  have := P.terminal
  omega

theorem cellGap {j k : ℤ} (h : j < k) : r.cell j+2*P.port < r.cell k := by
  have := P.room
  have := P.grid
  have := r.valid
  have u := mul_le_mul_of_nonneg_right (show j+1 ≤ k by omega) P.grid.2.2.le
  rw [add_mul,one_mul] at u
  have t := mul_le_mul_of_nonneg_right (show 2*j-1 ≤ 2*k-1 by omega)
    (P.liftBound (i := r.i) (by omega)).1
  unfold cell cellTime
  omega

end TriAPX.Patch.Dimensions.Lane
