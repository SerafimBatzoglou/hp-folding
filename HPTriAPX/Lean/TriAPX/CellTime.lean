module
public import TriAPX.Timetable

/-! Exact compensation for moving a test to another cell in a
satisfying phase. M is 100 cell spacings. The prescribed time and
total length have no remaining dependence on that phase. -/
@[expose] public section
namespace TriAPX

def approachExtra (M b p : ℤ) := p*M+200*p*b
def cellTime (M T i b step foot p j : ℤ) :=
  2*M+(20+i)*T-1 + j*step-foot + approachExtra M b p + (2*j-1)*b

def rowLength (M T i b cells left right budget p : ℤ) :=
  right-left+2*M+(20+i)*T-1 + approachExtra M b p + approachExtra M b (budget-p) +
    2*cells*b

theorem cell_shift {M step : ℤ} (grid : M = 100*step)
    (T i b foot p j : ℤ) :
    cellTime M T i b step foot p (j-100*p) = cellTime M T i b step foot 0 j := by
  rw [grid]
  unfold cellTime approachExtra
  ring

theorem row_shift (M T i b cells left right budget p : ℤ) :
    rowLength M T i b cells left right budget p =
      rowLength M T i b cells left right budget 0 := by
  unfold rowLength approachExtra
  ring

/-- This allows charging previous tests by exactly the same
additional word length at every phase. -/
theorem same_index {M step : ℤ} (grid : M = 100*step)
    (T i b foot p q j half previous : ℤ) :
    cellTime M T i b step foot p (j-100*p) - half + previous =
    cellTime M T i b step foot q (j-100*q) - half + previous := by
  rw [cell_shift grid,cell_shift grid]

namespace RowScale
variable {E R M m T q j b e : ℤ} (h : RowScale E R M m T q j b e) (minimum : 10 ≤ E)
include h minimum

theorem total {i x y l r a z budget : ℤ} (index : i ≤ q)
    (left : |l-y| ≤ T) (right : |r-x| ≤ T) (a₁ : a ≤ T) (a₂ : z ≤ T)
    (small : budget ≤ 4) (p : ℤ) :
    a + rowLength M T i b j l r budget p + z ≤
      x-y+2*M+budget*M+overhead q T j b e := by
  have t := h.toFloorScale.fine minimum
  have c := h.spacing_local
  have k := mul_le_mul_of_nonneg_right index t.2.le
  have u := mul_le_mul_of_nonneg_right small h.lift.1
  rw [row_shift]
  unfold rowLength approachExtra overhead
  rw [abs_le] at left right
  simp only [sub_zero,add_mul,mul_assoc,zero_mul] at *
  omega

theorem entry {i l y a j₀ half step c u : ℤ} (index : 1 ≤ i ∧ i ≤ q)
    (left : |l-y| ≤ T) (lead : 0 ≤ a ∧ a ≤ T)
    (start : 1 ≤ j₀ ∧ j₀ ≤ j) (socket : 0 ≤ half ∧ half ≤ e)
    (grid : M = 100*step) (target : 100000*(j₀*step-c) = u) (p : ℤ) :
    |100000*(a+cellTime M T i b step l p (j₀-100*p)-half - (c-y) - 2*M)-u| ≤
      100000*overhead q T j b e := by
  have t := h.toFloorScale.fine minimum
  have size := h.spacing_local
  have k := mul_le_mul_of_nonneg_right index.2 t.2.le
  have k' := mul_le_mul_of_nonneg_right index.1 t.2.le
  have v := mul_le_mul_of_nonneg_right start.2 h.lift.1
  have v' := mul_le_mul_of_nonneg_right start.1 h.lift.1
  have := h.lift.1
  rw [cell_shift grid,abs_le]
  rw [abs_le] at left
  unfold cellTime approachExtra overhead
  simp only [add_mul,sub_mul,mul_assoc,zero_mul,one_mul] at *
  omega

end RowScale
end TriAPX
