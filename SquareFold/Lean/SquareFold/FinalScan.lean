module

public import SquareFold.MixedScan

/-! The final interior test for the 30-by-30 case. Use both
pair limits at the same maxima. In one inventory either the
center pair limit improves or the opposite single limit does. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def finalFail (R T U S b δ B h c E F l r C : ℤ) : Bool :=
  let t := (B-δ)/2-minimumPairs E F h c
  let p := (E+h-1)/h
  let q := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/q) fun P =>
    decide (P = 2 ∧ T < E) ||
    allBetween (max q (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      decide (Q = 2 ∧ U < F) ||
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨
        8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails (minimumPairs (E-P) (F-Q) (h-1) (c-1)) ||
      allBetween 1 h fun t =>
        decide (t+(P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t) ||
        allBetween 1 c fun i =>
          decide (i+(Q-1)*min i (U-i) < F) ||
          let xs := (t-1).toNat :: packed (E-P+1-t).toNat (min t (T-t)-1).toNat
          let ys := (i-1).toNat :: packed (F-Q+1-i).toNat (min i (U-i)-1).toNat
          fails (runPairs xs ys)

def finalX (a y : ℤ) :=
  if y = 15 ∧ 25 ≤ a then (6:ℤ)
  else if y = 15 ∧ 24 ≤ a then 9
  else if y = 14 ∧ 28 ≤ a then 6
  else if y = 14 ∧ 27 ≤ a then 7
  else if y = 14 ∧ 25 ≤ a then 8
  else if y = 13 ∧ 26 ≤ a then 7
  else if y = 13 ∧ 23 ≤ a then 9
  else if 12 ≤ y ∧ y ≤ 14 ∧ 24 ≤ a then 9
  else if y = 11 ∧ 25 ≤ a then 15
  else 60

def finalY (a y : ℤ) :=
  if y = 15 ∧ 26 ≤ a then (10:ℤ)
  else if y = 15 ∧ 25 ≤ a then 12
  else if y = 14 ∧ 27 ≤ a then 12
  else if y = 14 ∧ 25 ≤ a then 13
  else if y = 13 ∧ 26 ≤ a then 14
  else 60

def finalSolo (a y : ℤ) :=
  if 14 ≤ y ∧ 27 ≤ a then (8:ℤ)
  else if y = 12 ∧ 25 ≤ a then 12
  else if y = 12 ∧ 24 ≤ a ∨ y = 11 ∧ 25 ≤ a then 14
  else 30

def finalTrial (W q x y k B H M l r E F g : ℤ) : Bool :=
  let a := E+q+r-x
  let b := y+k
  let c := min (finalSolo a y) (sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M)))
  let u := min (x-g) (x-(q-l+1)/2)
  let T := finalX a y + u
  let U := finalY a y
  let h := min (retained W x y H q l) (if y = 12 ∧ 24 ≤ a then 7+u else T)
  let δ := max 0 (a+b-(a-x)*k)
  let R := 2*((q-x)*r-q)+a+b-(a-x)*k
  let bill := arcTrial q x y k l r g
  let C := max (fastPrice q x y k l r) (8*bill)
  let reject := fun t z => finalFail R t U (q-g) b δ B h z E F l r C
  reject T c ||
    (decide (y = 14 ∧ a = 26) && reject (7+u) c && reject T (min c 8))

def finalCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  mixCut W q x y k B H M l r E F ||
    decide (W ≤ 22 ∧ E+q+r = 30 ∧ F+q+l = 30) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      finalTrial W q x y k B H M l r E F g

end SquareFold.Middle
