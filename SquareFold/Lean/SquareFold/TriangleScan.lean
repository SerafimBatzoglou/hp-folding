module

public import SquareFold.ArcScan

/-! Three X groups, an individual Y cap and two Y group limits
at score 32. Keep the marked charges from the two-block test. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def triangleFail (a R T S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    decide (W ≤ 32 ∧ P = 3 ∧ ((20 ≤ Y ∧ X+25 < E) ∨ (21 ≤ Y ∧ X+24 < E))) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let cap := min c 14
      let U := if Y = 22 then (20:ℤ) else 24
      decide (W ≤ 32 ∧ ((Y = 22 ∧ b = 22 ∧ 39 ≤ a ∧ c ≤ 12) ∨ (Y = 21 ∧ b = 23 ∧ 39 ≤ a ∧ c ≤ 14) ∨ (Y = 20 ∧ b = 24 ∧ 41 ≤ a ∧ c ≤ 14)) ∧ U < F ∧ Q ≤ 2) ||
      let high := W ≤ 32 ∧ ((Y = 22 ∧ b = 22 ∧ 39 ≤ a ∧ c ≤ 12) ∨ (Y = 21 ∧ b = 23 ∧ 39 ≤ a ∧ c ≤ 14) ∨ (Y = 20 ∧ b = 24 ∧ 41 ≤ a ∧ c ≤ 14))
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails a ||
        (decide (high ∧ U-2 ≤ F-Q) && fails (runPairs (packed (E-P).toNat (h-1).toNat) [(cap-1).toNat,(U-1-cap).toNat,(F-Q-(U-2)).toNat])) ||
        allBetween 1 h fun t =>
          decide (t + (P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t)

def triangleCap (W a h y u : ℤ) :=
  if W ≤ 32 ∧ y = 22 ∧ 40 ≤ a then min h (8+u)
  else if W ≤ 32 ∧ ((y = 21 ∧ 39 ≤ a) ∨ (y = 22 ∧ 38 ≤ a)) then min h (9+u)
  else if W ≤ 32 ∧ y = 20 ∧ 40 ≤ a then min h (11+u)
  else if W ≤ 32 ∧ y = 19 ∧ 41 ≤ a then min h (12+u)
  else h

/-- Simultaneously relax all g values to the common loss and q marks. -/
def triangleFirst (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  (decide (7 ≤ q ∧ 2*x+l < q)) ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 32 ∧ y = 22 ∧ b = 22 ∧ 39 ≤ a then min c0 12 else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    (decide (W ≤ 2*y) &&
     let u := x-(q-l+1)/2
     let h' := triangleCap W a h y u
     let T := u+Swing.allowance W y
     let R := 2*((q-x)*r-q)+a+b-(a-x)*k
     let reject := triangleFail a R T q W u y b δ B h' c E F l r
     (decide (7 ≤ q) && reject (if q+2 ≤ y then max (soloFloor q x l r) (splitCost q x y k l r) else soloFloor q x l r)) ||
     reject (fastPrice q x y k l r))

def triangleCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  triangleFirst W q x y k B H M l r E F ||
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 32 ∧ y = 22 ∧ b = 22 ∧ 39 ≤ a then min c0 12 else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    decide (W ≤ 2*y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := triangleCap W a h y u
      let T := u+Swing.allowance W y
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := triangleFail a R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
        decide (B < bill) || reject (8*bill)

namespace TriangleScan
def test (i : Fin 292) := Scan.both (Sparse.band (triangleCut (entry i).2) 0 64) i
end TriangleScan

end SquareFold.Middle
