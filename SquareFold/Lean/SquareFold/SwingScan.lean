module

public import SquareFold.CountScan
public import SquareFold.SwingBound

/-! Restore the singleton rounding saving on ordinary cuts and test the
two-run matching bound when exactly two X bins occur. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def swingFail (W x y δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*y ∧ P = 2 ∧ x + Swing.allowance W y < E) ||
    allBetween u (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      decide (8*B < C + 8*(P*Q+2*a) ∨ B < 4*P*Q+2*a+δ)
def twoRuns (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let h := retained W x y H q l
  let c := balanced W (E+q+r-x) (F+q+l) x k M
  let a := E+q+r-x
  let b := y+k
  let δ := max 0 (a+b-(a-x)*k)
  let bad := swingFail W x y δ B h c E F l r
  if sparse W q x y k B H M l r E F then true else if 7 ≤ q then
    (decide (flatReady q y k l r) && bad (flatCost q x k l r)) ||
      (decide (q+2 ≤ y) && bad (splitCost q x y k l r)) ||
      (decide (q+2 ≤ y ∧ 2 ≤ r) && allBetween 0 (q/2) fun f => bad (curveCost q x y k l r f))
  else false


namespace SwingScan
def test (i : Fin 292) := Scan.both (Sparse.band (twoRuns (entry i).2) 0 64) i
end SwingScan
end SquareFold.Middle
