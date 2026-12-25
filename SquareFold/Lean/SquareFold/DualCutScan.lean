module

public import SquareFold.SiteScan

/-! Bound the alternative product at zero short counts and
use all four comparisons at score 29. -/
@[expose] public section
namespace SquareFold.Middle

def doublePrice (q l r n m f g : ℤ) :=
  let A := l-n
  let B := r-m
  (f+A)*(g+B)+f*g+A*(g+B)+f*B-2*(f+g+A+B-q)-2*min (f-n) (g-m)

def dualBill (q l r n m f g : ℤ) :=
  let c := cornerBill q l r n m f g
  if 3 ≤ g+r ∧ 3 ≤ f+l then max c (doublePrice q l r n m f g) else c

def dualTrial (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else dualBill q l r n m f g +
          leastOver n (min x (x-q+f+l)) (cornerExtra q x y k l r m f g)) (min t l).toNat

def cap29 (y E d : ℤ) :=
  d+min 14 (min (max 9 (36-E+d)) (if 20 ≤ y then max 10 (35-E+d) else 14))

def refinedCap (W h y E d : ℤ) :=
  if W = 29 ∧ 19 ≤ y then min h (cap29 y E d) else h

def dualCuts (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M)
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    let d := x-(q-l+1)/2
    trialFail W x y b δ B (refinedCap W h y E d) c E F l r (fastPrice q x y k l r) ||
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let h' := refinedCap W h y E (min (x-g) d)
      trialFail W x y b δ B h' c E F l r (fastPrice q x y k l r) ||
      trialFail W x y b δ B h' c E F l r (8*dualTrial q x y k l r g)

namespace DualCutScan
def test (i : Fin 292) := Scan.both (Sparse.band (dualCuts (entry i).2) 0 64) i
end DualCutScan

end SquareFold.Middle
