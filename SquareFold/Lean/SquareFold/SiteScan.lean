module

public import SquareFold.SlotScan

/-! A finer weight cut at the cost of at most one broken double. -/
@[expose] public section
namespace SquareFold.Middle

def bisected (W a L x k c : ℤ) :=
  if 3*x ≤ W ∧ 2*(W+k)+5 ≤ 2*a+x then min c (2*W-L-x) else c

def halves (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M)
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    trialFail W x y b δ B h c E F l r (fastPrice q x y k l r) ||
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      trialFail W x y b δ B h c E F l r (8*trialBill q x y k l r g)

namespace SiteScan
def test (i : Fin 292) := Scan.both (Sparse.band (halves (entry i).2) 0 64) i
end SiteScan

end SquareFold.Middle
