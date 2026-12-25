module

public import SquareFold.PeeledArea

/-! Optimize the bilinear lower bound on a rectangle and one exterior
strip. The difference in bin counts bounds the narrow side. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def priceBox (E F d P Q : ℤ) := d*P*Q + 2*(E-P)*(F-Q)

def floorBox (E F d u : ℤ) :=
  min (3*E*d) (min (6*d+2*(E-2)*(F-3)) (2*u*d+2*(E-2)*(F-u)))

variable {E F d P Q u : ℤ}

theorem box_inside (dp : 1 ≤ d) (p : 2 ≤ P) (q : 3 ≤ Q) (pe : P ≤ E)
    (qu : Q ≤ u) : floorBox E F d u ≤ priceBox E F d P Q := by
  unfold floorBox priceBox
  by_cases a : (d+2)*Q ≤ 2*F
  · apply le_trans (min_le_left _ _)
    linarith only [mul_nonneg (sub_nonneg.mpr pe) (sub_nonneg.mpr a),
      mul_nonneg (show 0 ≤ Q-3 by omega) (mul_nonneg (show 0 ≤ E by omega) (show 0 ≤ d by omega))]
  have b := mul_nonneg (show 0 ≤ P-2 by omega) (show 0 ≤ (d+2)*Q-2*F by omega)
  apply le_trans (min_le_right _ _)
  by_cases small : E ≤ d+2
  · apply le_trans (min_le_left _ _)
    linarith only [b,mul_nonneg (show 0 ≤ Q-3 by omega) (sub_nonneg.mpr small)]
  apply le_trans (min_le_right _ _)
  linarith only [b,mul_nonneg (sub_nonneg.mpr qu) (show 0 ≤ E-(d+2) by omega)]

theorem box_bound (dp : 1 ≤ d) (p : 2 ≤ P) (q : 3 ≤ Q) (pe : P ≤ E)
    (coef : 2*E ≤ 4*(d+2)) (gap : Q ≤ P+u-3) (upos : 3 ≤ u) :
    floorBox E F d u ≤ priceBox E F d P Q := by
  by_cases qu : Q ≤ u
  · exact box_inside dp p q pe qu
  apply le_trans (box_inside (F := F) dp p (le_refl 3) pe upos)
  have pos : 0 ≤ (d+2)*P-2*E := by
    linarith only [coef,mul_nonneg (show 0 ≤ d+2 by omega) (show 0 ≤ P-4 by omega)]
  unfold priceBox
  linarith only [mul_nonneg (show 0 ≤ Q-3 by omega) pos]

theorem bill_box {Z X Y : ℤ}
    (dp : 1 ≤ d) (p : 2 ≤ P) (q : 3 ≤ Q)
    (coef : 2*E ≤ 4*(d+2)) (gap : Q ≤ P+u-3) (upos : 3 ≤ u)
    (e : E ≤ X) (f : F ≤ Y) (yq : Q ≤ Y)
    (basic : P*Q ≤ Z) (area : (X-P)*(Y-Q) ≤ d*(Z-P*Q)) :
    floorBox E F d u ≤ d*(2*Z-P*Q) := by
  have zd := mul_le_mul_of_nonneg_left basic (show 0 ≤ d by omega)
  by_cases pe : P ≤ E
  · have a := box_bound (F := F) dp p q pe coef gap upos
    unfold priceBox at a
    linarith only [a,area,mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr yq),
      mul_nonneg (sub_nonneg.mpr pe) (sub_nonneg.mpr f)]
  apply le_trans (min_le_left _ _)
  linarith only [zd,mul_nonneg (show 0 ≤ P*Q-3*E by
    linarith only [show E < P by omega,mul_nonneg (show 0 ≤ P by omega)
      (show 0 ≤ Q-3 by omega)]) (show 0 ≤ d by omega)]

end SquareFold.Middle
