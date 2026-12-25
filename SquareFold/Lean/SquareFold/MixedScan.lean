module

public import SquareFold.SharedScan

/-! Numerical interior comparison for 64. The center limit and
the opposite-arm tests apply to the same numbers of bins. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def firstTwo (a b y u T : ℤ) : ℤ :=
  if 18 ≤ b ∧ 12 ≤ y ∧ 30 ≤ a then min T (u+7)
  else if 18 ≤ b ∧ 12 ≤ y ∧ 25 ≤ a then min T (u+9)
  else if 17 ≤ b ∧ 11 ≤ y ∧ 27 ≤ a then min T (u+10)
  else if 17 ≤ b ∧ 11 ≤ y ∧ 25 ≤ a then min T (u+13)
  else T

def yEx (a b y F Q : ℤ) := decide (
    Q ≤ 1 ∧ 17 ≤ F ∧ b = 20 ∧ 10 ≤ y ∧ 27 ≤ a ∨
    Q ≤ 2 ∧ 18 ≤ F ∧ b = 18 ∧ 12 ≤ y ∧ 28 ≤ a ∨
    Q ≤ 2 ∧ 15 ≤ F ∧ b = 17 ∧ 14 ≤ y ∧ 28 ≤ a)

def mixedFail (a y : ℤ) (R T S b δ B E F l r C h c H K u k : ℤ) : Bool :=
  let t := (B-δ)/2-minimumPairs E F h c
  let p := (E+h-1)/h
  let q := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/q) fun P =>
    decide (P = 2 ∧ T < E ∨ P*H + u < E) ||
    allBetween (max q (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨
        8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      yEx a b y F Q || decide (Q*K + k < F) ||
      fails (minimumPairs (E-P) (F-Q) (h-1) (c-1)) ||
      fails (sharedPairs E F P Q H K h c u k) ||
      allBetween 1 h fun j =>
        decide (j+(P-1)*min j (T-j) < E) || fails (peakPairs E F P Q T c j)

def mixTrial (W q x y k B H M l r E F g : ℤ) : Bool :=
  let a := E+q+r-x
  let b := y+k
  let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
  let h := retained W x y H q l
  let u := min (x-g) (x-(q-l+1)/2)
  let T := if W ≤ 2*y then u+Swing.allowance W y else 2*h
  let J := shareX a y h
  let K := shareY a y c
  let δ := max 0 (a+b-(a-x)*k)
  let R := 2*((q-x)*r-q)+a+b-(a-x)*k
  let reject := fun cost => mixedFail a y R (firstTwo a b y u T) (q-g) b δ B E F l r cost
    (min h (J+u)) (min c (K+k)) J K u k
  reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
    decide (B < bill) || reject (8*bill)

def mixCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  returns W q x y k B H M l r E F ||
  decide (W ≤ 23) &&
  allBetween 0 (min x (min (q-l) (q/2))) fun g =>
    mixTrial W q x y k B H M l r E F g

end SquareFold.Middle
