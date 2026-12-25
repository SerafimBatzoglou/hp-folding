module

public import SquareFold.BinMinimum
public import SquareFold.SixPrice
public import SquareFold.ShiftScan

/-! Reuse the two readings of the same tiling, the two-bin
constraint and both cuts. Keep the largest X part explicitly. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def edgeSaving (k x g u : ℤ) := if k = 0 ∧ 2*x < 2*g+u then (2:ℤ) else 0

def tiltedBill (q l r n m f g : ℤ) :=
  let A := l-n
  let B := r-m
  let I := q-2*f-A
  let J := q-2*g-B
  let C := min r I
  let D := min l J
  let base := (q-f)*(q-g)+f*g+A*(q-g-J)+f*B-3*q+2*f+2*g+I+J-min (f-n) (g-m)
  base + 2*(f-g-B) + max (I+cornerMin (r-J) (l-I-3) C D) (J+cornerMin (r-J+1) (l-I-4) C D)

def linkTrial (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else max (dualBill q l r n m f g) (tiltedBill q l r n m f g) +
          leastOver n (min x (x-q+f+l)) (fun u =>
            cornerExtra q x y k l r m f g u + edgeSaving k x g u)) (min t l).toNat

def peakFail (R T S W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    decide (W ≤ 26 ∧ 17 ≤ Y ∧ P = 3 ∧ X+21 < E) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      let fails := fun z => decide (B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C + 8*(2*P*Q - min P S*Q + 2*z))
      fails a ||
        allBetween 1 h fun t =>
          decide (t + (P-1)*min t (T-t) < E) || fails (peakPairs E F P Q T c t)

def cap26 (y E d : ℤ) :=
  d+min 12 (min (max 8 (30-E+d)) (max 9 ((if 18 ≤ y then 29 else 30)-E+d)))

def peakCap (W h y E d : ℤ) :=
  if W ≤ 26 ∧ 17 ≤ y then min h (cap26 y E d) else h

def linked (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  returns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := sixCap W a (F+q+l) x k q l (bisected W a (F+q+l) x k (balanced W a (F+q+l) x k M))
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    decide (W ≤ 2*y) &&
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let u := min (x-g) (x-(q-l+1)/2)
      let h' := peakCap W h y E u
      let T := u+Swing.allowance W y
      let R := 2*((q-x)*r-q)+a+b-(a-x)*k
      let reject := peakFail R T (q-g) W u y b δ B h' c E F l r
      reject (fastPrice q x y k l r) || reject (8*linkTrial q x y k l r g)

namespace LinkScan
def test (i : Fin 292) := Scan.both (Sparse.band (linked (entry i).2) 0 64) i
end LinkScan

end SquareFold.Middle
