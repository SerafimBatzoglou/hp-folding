module

public import SquareFold.ReturnScan

/-! Refine the Y cap by shifting one of the two cuts by a unit. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def returnedTest (W c : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    let d := x-(q-l+1)/2
    let top := fastPrice q x y k l r
    trialFail W d y b δ B (finalCap W h y E d) c E F l r top ||
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) d
      let h' := finalCap W h y E u
      returnFail (q-g) W u y b δ B h' c E F l r top ||
      returnFail (q-g) W u y b δ B h' c E F l r (8*dualTrial q x y k l r g)

def shifted (W a L x k q l c : ℤ) :=
  if W = 34 ∧ 3*x ≤ W ∧ 2*blockTarget W k + 2*x-q+l < a then min c (2*(W-1)-L-x) else c

def offsetCuts (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let a := E+q+r-x
  let c := bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M)
  returnedTest W (shifted W a (F+q+l) x k q l c) q x y k B H M l r E F

namespace ShiftScan
def test (i : Fin 292) := Scan.both (Sparse.band (offsetCuts (entry i).2) 0 64) i
end ShiftScan

end SquareFold.Middle
