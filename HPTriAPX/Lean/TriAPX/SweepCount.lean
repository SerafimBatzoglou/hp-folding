module
public import TriAPX.SweepRow

/-! A telescoping sum for the nonreserved widths. Work in doubled
units to avoid division and keep both halves polynomial. -/
@[expose] public section
namespace TriAPX.Sweep
variable (S : Sweep) {i : ℤ}

def count (i : ℤ) :=
  if i ≤ S.r then 2*S.r*i+i*(i-1)
  else 6*S.r^2-2*S.r*(2*S.r-i)-(2*S.r-i)*(2*S.r-i+1)

theorem change_count (i : ℤ) : S.count (i+1) = S.count i+2*S.width i := by
  unfold count width hi lo
  rcases lt_trichotomy i S.r with h|h|h
  · rw [ite_eq_left (by omega),ite_eq_left h.le,min_eq_left (by omega),max_eq_right (by omega)]
    ring
  · subst i
    rw [ite_eq_right (by omega),ite_eq_left le_rfl,min_eq_left (by omega),max_eq_right (by omega)]
    ring
  rw [ite_eq_right (by omega),ite_eq_right h.not_ge,min_eq_right (by omega),max_eq_left (by omega)]
  ring

theorem total_count : S.count (2*S.r) = 6*S.r^2 := by
  have := S.large
  rw [count,ite_eq_right (by omega)]
  ring

theorem initial_count (v : 0 < 2*S.r) :
    2*((S.row 0 le_rfl v).len+S.c) = S.count 1 := by
  have := S.large
  simp only [row,first,ite_true,hi,count]
  rw [min_eq_left (by omega),ite_eq_left (by omega)]
  ring

theorem row_count (u : 0 < i) (v : i < 2*S.r) :
    2*((S.row i u.le v).len+1) = S.count (i+1)-S.count i := by
  rw [S.change_count]
  simp only [row,first,ite_eq_right u.ne',width]
  ring

end TriAPX.Sweep
