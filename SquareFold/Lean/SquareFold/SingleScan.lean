module

public import SquareFold.LinkScan

/-! A singleton against a second-only Y unit can earn a second
credit. Use its own bound on openings, and charge one terminal per Y. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def singleBill (x q l r n m f g : ℤ) :=
  let A := l-n
  let B := r-m
  let I := q-2*f-A
  let J := q-2*g-B
  let C := min r I
  let D := min l J
  let base := (q-f)*(q-g)+f*g+A*(q-g-J)+f*B-3*q+2*f+2*g+I+J-min (f-n) (g-m)
  let e := max 0 (q-f-x)
  let z := e-2
  base + z*J-e + max (I+cornerMin (r-J-2) (l-I-1-z) C D)
    (J+cornerMin (r-J-1) (l-I-2-z) C D)

def singleTrial (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else max (dualBill q l r n m f g) (singleBill x q l r n m f g) +
          leastOver n (min x (x-q+f+l)) (fun u =>
            cornerExtra q x y k l r m f g u)) (min t l).toNat

def cap22 (y E d : ℤ) :=
  d+min 10 (min (max 6 (26-E+d)) (max 7 ((if 15 ≤ y then 24 else 25)-E+d)))

def singleCap (W h y E d : ℤ) :=
  if W ≤ 22 ∧ 14 ≤ y then min h (cap22 y E d) else h

def singleCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    decide (W ≤ 2*y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := singleCap W h y E u
      let T := u+Swing.allowance W y
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := peakFail R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || let bill := singleTrial q x y k l r g
        decide (B < bill) || reject (8*bill)

namespace SingleScan
def test (i : Fin 292) := Scan.both (Sparse.band (singleCut (entry i).2) 0 64) i
end SingleScan

end SquareFold.Middle
