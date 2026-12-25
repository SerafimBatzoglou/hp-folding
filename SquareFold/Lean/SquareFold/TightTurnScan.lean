module

public import SquareFold.ArcScan

/-! Three X groups, an individual Y cap and two Y group limits
at score 25. Keep the marked charges from the two-block test. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def tightTurnFail (a R T S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (P = 2 ∧ T < E) ||
    decide (W ≤ 25 ∧ P = 3 ∧ ((Y = 15 ∧ 32 ≤ a ∧ X+20 < E) ∨ (Y = 16 ∧ 31 ≤ a ∧ X+17 < E))) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let J := if (Y = 17 ∧ 31 ≤ a) ∨ (Y = 16 ∧ 31 ≤ a) then (7:ℤ) else 8
      let high := W ≤ 25 ∧ ((Y = 17 ∧ 30 ≤ a) ∨ (Y = 16 ∧ 31 ≤ a) ∨ (Y = 15 ∧ 32 ≤ a)) ∧ c ≤ 2*J
      let U := 2*J+b-Y
      decide (high ∧ U < F ∧ Q ≤ 2) ||
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails a ||
        allBetween 1 h fun t =>
          decide (t + (P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t) ||
          (decide high && allBetween 1 c fun i =>
            decide (i+(Q-1)*min i (U-i) < F) ||
            let xs := (t-1).toNat :: packed (E-P+1-t).toNat (min t (T-t)-1).toNat
            let ys := (i-1).toNat :: packed (F-Q+1-i).toNat (min i (U-i)-1).toNat
            fails (runPairs xs ys))

def tightTurnCap (W a h y u : ℤ) :=
  if W ≤ 25 ∧ y = 17 ∧ 32 ≤ a then min h (6+u)
  else if W ≤ 25 ∧ y = 17 ∧ 29 ≤ a then min h (7+u)
  else if W ≤ 25 ∧ y = 16 ∧ 30 ≤ a then min h (8+u)
  else if W ≤ 25 ∧ y = 15 ∧ 31 ≤ a then min h (9+u)
  else h

def tightTurnPair (W a y : ℤ) :=
  if W ≤ 25 ∧ y = 16 ∧ 32 ≤ a then min 13 (Swing.allowance W y)
  else if W ≤ 25 ∧ y = 16 ∧ 31 ≤ a then min 15 (Swing.allowance W y)
  else if W ≤ 25 ∧ y = 15 ∧ 32 ≤ a then min 17 (Swing.allowance W y)
  else Swing.allowance W y

/-- Simultaneously relax all g values to the common loss and q marks. -/
def tightTurnFirst (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  (decide (7 ≤ q ∧ 2*x+l < q)) ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 25 ∧ y = 17 ∧ 31 ≤ a then min c0 (8+k) else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    (let u := x-(q-l+1)/2
     let h' := tightTurnCap W a h y u
     let T := if W ≤ 2*y then u+tightTurnPair W a y else 2*h'
     let R := 2*((q-x)*r-q)+a+b-(a-x)*k
     let reject := tightTurnFail a R T q W u y b δ B h' c E F l r
     (decide (7 ≤ q) && reject (if q+2 ≤ y then max (soloFloor q x l r) (splitCost q x y k l r) else soloFloor q x l r)) ||
     reject (fastPrice q x y k l r))

def tightTurnCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  tightTurnFirst W q x y k B H M l r E F ||
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c0 := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let c := if W ≤ 25 ∧ y = 17 ∧ 31 ≤ a then min c0 (8+k) else c0
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := tightTurnCap W a h y u
      let T := if W ≤ 2*y then u+tightTurnPair W a y else 2*h'
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := tightTurnFail a R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
        decide (B < bill) || reject (8*bill) ||
        (decide (W ≤ 25 ∧ y = 16 ∧ 32 ≤ a) &&
          tightTurnFail a R T (q-g) W u y b δ B (min h' (4+u)) c E F l r (8*bill) &&
          tightTurnFail a R T (q-g) W u y b δ B h' (min c (8+k)) E F l r (8*bill))

namespace TightTurnScan
def test (i : Fin 292) := Scan.both (Sparse.band (tightTurnCut (entry i).2) 0 64) i
end TightTurnScan

end SquareFold.Middle
