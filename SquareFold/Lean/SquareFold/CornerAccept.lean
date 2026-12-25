module

public import SquareFold.CornerPrice
public import SquareFold.TwinAccept

/-! The rectangle estimate applies to the same pair of physical arms. -/
@[expose] public section
namespace SquareFold.Units
open Middle

theorem corners_sound (W : ℤ) : WithSwing W (corners W) := by
  intro s t xs ys q x y k B H M E F p l r eq num nx sing px py e f ordinary two posted gap prior
  unfold corners
  exact Bool.or_eq_false_iff.mpr
    ⟨exact_marks_sound W s t eq num nx sing px py e f ordinary two posted gap prior,
     px.swing_accept py e f ordinary posted two gap
       (mul_le_mul_of_nonneg_left (Bonus.corner_price s t eq num nx sing) (by decide))⟩

end SquareFold.Units
