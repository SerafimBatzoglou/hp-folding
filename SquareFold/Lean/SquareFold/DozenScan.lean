module

public import SquareFold.ArcScan

/-! Three X groups, an individual Y cap and two Y group limits
at score 24. Keep the marked charges from the two-block test. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def dozenFail (a R T S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    decide (W ≤ 24 ∧ P = 3 ∧ ((15 ≤ Y ∧ X+18 < E) ∨ (16 ≤ Y ∧ X+17 < E))) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let cap := min c 11
      let U := if Y = 16 then (15:ℤ) else 18
      decide (W ≤ 24 ∧ ((Y = 16 ∧ b = 17 ∧ 29 ≤ a ∧ c ≤ 11) ∨ (Y = 15 ∧ b = 18 ∧ 30 ≤ a ∧ c ≤ 10)) ∧ U < F ∧ Q ≤ 2) ||
      let high := W ≤ 24 ∧ ((Y = 16 ∧ b = 17 ∧ 29 ≤ a ∧ c ≤ 11) ∨ (Y = 15 ∧ b = 18 ∧ 30 ≤ a ∧ c ≤ 10))
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails a ||
        (decide (high ∧ U-2 ≤ F-Q) && fails (runPairs (packed (E-P).toNat (h-1).toNat) [(cap-1).toNat,(U-1-cap).toNat,(F-Q-(U-2)).toNat])) ||
        allBetween 1 h fun t =>
          decide (t + (P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t)

def dozenCap (W a h y u : ℤ) :=
  if W ≤ 24 ∧ ((y = 16 ∧ 28 ≤ a) ∨ (y = 15 ∧ 29 ≤ a)) then min h (7+u)
  else if W ≤ 24 ∧ y = 14 ∧ 31 ≤ a then min h (10+u)
  else h

/-- Simultaneously relax all g values to the common loss and q marks. -/
def dozenFirst (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  (decide (7 ≤ q ∧ 2*x+l < q)) ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 24 ∧ y = 16 ∧ b = 17 ∧ 30 ≤ a then min c0 9 else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    (decide (W ≤ 2*y) &&
     let u := x-(q-l+1)/2
     let h' := dozenCap W a h y u
     let T := u+Swing.allowance W y
     let R := 2*((q-x)*r-q)+a+b-(a-x)*k
     let reject := dozenFail a R T q W u y b δ B h' c E F l r
     (decide (7 ≤ q) && reject (if q+2 ≤ y then max (soloFloor q x l r) (splitCost q x y k l r) else soloFloor q x l r)) ||
     reject (fastPrice q x y k l r))

def dozenCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  dozenFirst W q x y k B H M l r E F ||
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 24 ∧ y = 16 ∧ b = 17 ∧ 30 ≤ a then min c0 9 else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    decide (W ≤ 2*y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := dozenCap W a h y u
      let T := u+Swing.allowance W y
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := dozenFail a R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
        decide (B < bill) || reject (8*bill)

namespace DozenScan
def test (i : Fin 292) := Scan.both (Sparse.band (dozenCut (entry i).2) 0 64) i
end DozenScan

end SquareFold.Middle
