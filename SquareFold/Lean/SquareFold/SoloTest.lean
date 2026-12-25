module

public import SquareFold.BlockScreen
public import SquareFold.BandScan

/-! Charge the marks that cannot fit on X doubles. Test the older
bill first to avoid constructing run lists where it already suffices. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def soloFloor (q x l r : ℤ) :=
  4*(q^2-q)-8*(q-max l r)+firstCoeff q l r * max 0 (q-2*x)

def soloFail (B H M Y E F C : ℤ) :=
  curveFail B H M E F C || decide (12*B < C + 24*minimumPairs E F H Y)

def soloReject (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let Y := blockCap W (E+q+r-x) (F+q+l) x k M
  decide (2*x+l < q) || soloFail B H M Y E F (splitCost q x y k l r) ||
    soloFail B H M Y E F (soloFloor q x l r) ||
    (decide (2 ≤ r) && allBetween 0 (q/2) fun f =>
      soloFail B H M Y E F (curveCost q x y k l r f))

def soloTest (i : Fin 292) :=
  Scan.both (chargeTest (soloReject (entry i).2)) i

end SquareFold.Middle
