module

public import SquareFold.TwinScan

/-! Keep the exact loss from the difference between long first-only counts. -/
@[expose] public section
namespace SquareFold.Middle

def markCorrection (l r A B : ℤ) := l*A+r*B-(A-B)^2

def exactMarkRow (q x y k l r f u : ℤ) :=
  let A := max 0 (max (l-min u f) (l+max l r-q))
  let B := max 0 (r+max l r-q)
  twinRow q x y k l r f u + markCorrection l r A B

def exactMarkPrice (q x y k l r : ℤ) :=
  leastTo (fun f => leastTo (exactMarkRow q x y k l r f) x.toNat) (q/2).toNat

def exactMarks (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  twins W q x y k B H M l r E F ||
    (decide (10 ≤ q ∧ 2 ≤ l ∧ 2 ≤ r) &&
      let a := E+q+r-x
      let h := retained W x y H q l
      let c := balanced W a (F+q+l) x k M
      let δ := max 0 (a+(y+k)-(a-x)*k)
      swingFail W x y δ B h c E F l r (exactMarkPrice q x y k l r))

namespace ExactMarkScan
def test (i : Fin 292) := Scan.both (Sparse.band (exactMarks (entry i).2) 0 64) i
end ExactMarkScan
end SquareFold.Middle
