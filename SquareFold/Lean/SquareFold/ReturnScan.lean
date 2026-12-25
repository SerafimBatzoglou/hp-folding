module

public import SquareFold.DualCutScan

/-! Use one g for the number of marked Y units, the omitted
centers and the alternative product price. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def returnFail (S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      decide (B < 4*P*Q+2*a+δ ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*a))

def cap34 (y E d : ℤ) :=
  d+min 16 (min (max 10 (42-E+d)) (max 11 ((if 23 ≤ y then 40 else 41)-E+d)))

def finalCap (W h y E d : ℤ) :=
  if W ≤ 34 ∧ 22 ≤ y then min h (cap34 y E d) else h

def returns (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M)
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

namespace ReturnScan
def test (i : Fin 292) := Scan.both (Sparse.band (returns (entry i).2) 0 64) i
end ReturnScan

end SquareFold.Middle
