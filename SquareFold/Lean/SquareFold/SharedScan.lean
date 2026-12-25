module

public import SquareFold.SharedLimits
public import SquareFold.ArcScan

/-! A count comparison for lists with a common budget for sites
over the usual limits. The two posted costs use the same lists. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def sharedFail (R T S b δ B E F l r C h c H K u k : ℤ) : Bool :=
  let t := (B-δ)/2-minimumPairs E F h c
  let p := (E+h-1)/h
  let q := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/q) fun P =>
    decide (P = 2 ∧ T < E ∨ P*H + u < E) ||
    allBetween (max q (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨
        8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      decide (Q*K + k < F) ||
      fails (minimumPairs (E-P) (F-Q) (h-1) (c-1)) ||
      fails (sharedPairs E F P Q H K h c u k) ||
      allBetween 1 h fun j =>
        decide (j+(P-1)*min j (T-j) < E) || fails (peakPairs E F P Q T c j)

def sharedTrial (W q x y k B H M l r E F g : ℤ) : Bool :=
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
  let reject := fun cost => sharedFail R T (q-g) b δ B E F l r cost
    (min h (J+u)) (min c (K+k)) J K u k
  reject (fastPrice q x y k l r) || let bill := arcTrial q x y k l r g
    decide (B < bill) || reject (8*bill)

def sharedCut (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  returns W q x y k B H M l r E F ||
  decide (W ≤ 23) &&
  allBetween 0 (min x (min (q-l) (q/2))) fun g =>
    sharedTrial W q x y k B H M l r E F g

end SquareFold.Middle
