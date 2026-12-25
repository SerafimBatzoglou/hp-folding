module
public import TriAPX.ThinRoute

/-! A replacement with exactly the length of the disk subword. -/
@[expose] public section
namespace TriAPX.Thin

/-- The ceiling of 4R²/H, with two extra sites of width. -/
def width (R H : ℤ) := (4*R^2+H-1)/H+2

theorem capacity (R : ℤ) {H : ℤ} (h : 0 < H) :
    0 ≤ width R H ∧ 4*R^2 ≤ H*width R H ∧ H*width R H < 4*R^2+3*H := by
  let x := 4*R^2+H-1
  have p : 0 ≤ x := by unfold x; have := sq_nonneg R; omega
  have a := Int.ediv_nonneg p h.le
  have m := Int.emod_add_mul_ediv x H
  have l := Int.emod_nonneg x h.ne'
  have u := Int.emod_lt_of_pos x h
  unfold width
  rw [mul_add]
  unfold x at a m l u
  omega

variable {T H : ℤ} (A : Slots.Outer 1 T)
local notation "J" => Slots.spanBudget 1 T

def disk (large : A.S.K ≤ A.S.R) (h : 4 ≤ H) (small : H ≤ A.S.R) (even : H%2 = 0) :
    Fit (25*J) H (width A.S.R H) A.slide.len := by
  have p := A.budget_pos
  have t := A.scale
  have m := A.slide_size large
  have v : 2*A.S.R ≤ A.S.R^2 := by
    rw [sq]
    exact mul_le_mul_of_nonneg_right (by omega) (by omega)
  have g := capacity A.S.R (H := H) (by omega)
  exact exactLength (by omega) (by omega) even g.1 (by omega) (by omega)

end TriAPX.Thin
