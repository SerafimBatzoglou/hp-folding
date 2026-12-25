module

public import SquareFold.Curve
public import SquareFold.ChargeTest

/-! Search only the fully marked X count after the earlier rejections. -/
@[expose] public section
namespace SquareFold.Middle

def curveExtra (q x y k l r f : ℤ) :=
  let d := firstCoeff q l r
  let e := secondCoeff q l r
  let h := x-q+f+l-2
  let simple := firstPayment d q y l + e*max 0 (2*r-q) +
    8*Units.Bonus.spare (max 0 (x-q+f)) (max 0 (r-k))
  if 0 ≤ k ∧ k < r ∧ r ≤ y-q ∧ 0 ≤ h then
    max simple (min d (8*(y-q-r))*(l-1) +
      min (e*k+8*(r-k-1)*h) (8*(r-1)*h)-16)
  else simple

def curveCost (q x y k l r f : ℤ) :=
  4*(q^2-q)-8*(q-max l r) + curvature q l r f + curveExtra q x y k l r f

def curveFail (B H M E F C : ℤ) : Bool :=
  decide (12*B < C + 24*pairedZ E F H M ∨
    (H < E ∧ M < F ∧ 8*B < C + 16*min E F) ∨
    (M < min E F ∧ B ≤ 2*min E F+6*M+6 ∧ 8*B < C + 8*trimCharge E F M B))

def curveReject : ChargeTest := fun q x y k B H M l r E F =>
  curveFail B H M E F (splitCost q x y k l r) ||
    (decide (2 ≤ r) && allBetween 0 (q/2) fun f =>
      curveFail B H M E F (curveCost q x y k l r f))

end SquareFold.Middle
