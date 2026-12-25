module

public import SquareFold.SingleScan

/-! Two separated center blocks at score 27. Retain the marked
singleton and tilted estimates in the same minimization. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def arcFail (a R T S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    decide (W ≤ 26 ∧ 17 ≤ Y ∧ P = 3 ∧ X+21 < E) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      decide (W ≤ 27 ∧ Y = 18 ∧ b = 19 ∧ 34 ≤ a ∧ c ≤ 11 ∧ 20 ≤ F ∧ Q ≤ 2) ||
      let high := W ≤ 27 ∧ Y = 18 ∧ b = 19 ∧ 34 ≤ a ∧ c ≤ 11
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails a ||
        (decide (high ∧ 17 ≤ F-Q) && fails (runPairs (packed (E-P).toNat (h-1).toNat) [10,7,(F-Q-17).toNat])) ||
        allBetween 1 h fun t =>
          decide (t + (P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t)

def arcTrial (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else max (max (dualBill q l r n m f g) (tiltedBill q l r n m f g)) (singleBill x q l r n m f g) +
          leastOver n (min x (x-q+f+l)) (fun u =>
            cornerExtra q x y k l r m f g u)) (min t l).toNat

def arcCap (W a h y u : ℤ) :=
  if W ≤ 27 ∧ y = 18 ∧ 33 ≤ a then min h (9+u)
  else if W ≤ 27 ∧ y = 17 ∧ 34 ≤ a then min h (11+u)
  else h

def arcCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    decide (W ≤ 2*y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := arcCap W a h y u
      let T := u+Swing.allowance W y
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := arcFail a R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
        decide (B < bill) || reject (8*bill)

namespace ArcScan
def test (i : Fin 292) := Scan.both (Sparse.band (arcCut (entry i).2) 0 64) i
end ArcScan

end SquareFold.Middle
