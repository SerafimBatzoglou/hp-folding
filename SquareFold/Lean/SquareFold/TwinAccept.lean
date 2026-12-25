module

public import SquareFold.TwinPrice
public import SquareFold.SwingAccept

/-! The refined test uses the same two-run witnesses. -/
@[expose] public section
namespace SquareFold.Units
open Middle

theorem twins_sound (W : ℤ) : WithSwing W (twins W) := by
  intro s t xs ys q x y k B H M E F p l r eq num nx sing px py e f ordinary two posted gap prior
  unfold twins
  exact Bool.or_eq_false_iff.mpr
    ⟨swing_sound W s t eq num nx sing px py e f ordinary two posted gap prior,
     px.swing_accept py e f ordinary posted two gap (Bonus.twin_price s t eq num nx sing)⟩

theorem exact_marks_sound (W : ℤ) : WithSwing W (exactMarks W) := by
  intro s t xs ys q x y k B H M E F p l r eq num nx sing px py e f ordinary two posted gap prior
  unfold exactMarks
  refine Bool.or_eq_false_iff.mpr
    ⟨twins_sound W s t eq num nx sing px py e f ordinary two posted gap prior,?_⟩
  apply Bool.and_eq_false_iff.mpr
  by_cases ok : 10 ≤ q ∧ 2 ≤ l ∧ 2 ≤ r
  · exact Or.inr (px.swing_accept py e f ordinary posted two gap
      ((Bonus.marked_prices s t eq num nx sing).2 ok))
  exact Or.inl (decide_eq_false ok)

end SquareFold.Units
