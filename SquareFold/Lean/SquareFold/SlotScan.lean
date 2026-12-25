module

public import SquareFold.CornerScan

/-! Four fixed slot intervals at target 41. First apply a lower price
independent of g. Then fix g in the capacity and the matrix together. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def trialBill (q x y k l r g : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver (max n (q-x-l+n)) (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastOver (max 0 (r+2*g-q)) (min g (min t r)) fun m =>
        if m > g ∨ m > min t r ∨ f > min x (min (q-r) ((q-l+n)/2)) then 1000000
        else cornerBill q l r n m f g +
          leastOver n (min x (x-q+f+l)) (cornerExtra q x y k l r m f g)) (min t l).toNat

def trialFail (W X Y b δ B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := (B-δ)/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    decide (W ≤ 2*Y ∧ P = 2 ∧ X + SquareFold.Swing.allowance W Y < E) ||
    allBetween (max u (P-b+(F+1)/2)) (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      decide (B < 4*P*Q+2*a+δ ∨ 8*B < C + 8*(P*Q+2*a))

def fastPrice (q x y k l r : ℤ) :=
  if 10 ≤ q ∧ 2 ≤ l ∧ 2 ≤ r then exactMarkPrice q x y k l r
  else twinPrice q x y k l r

def slotCap (y E d : ℤ) :=
  d+min 20 (if y ≥ 28 then max 15 (51-E+d) else
        if y ≥ 27 then max 13 (52-E+d) else 20)

def slots (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let b := y+k
    let c := balanced W a (F+q+l) x k M
    let δ := max 0 (a+b-(a-x)*k)
    let h := retained W x y H q l
    let d := x-(q-l+1)/2
    decide (W = 41 ∧ 21 ≤ y) &&
    (trialFail W x y b δ B (min h (slotCap y E d)) c E F l r (fastPrice q x y k l r) ||
    allBetween 0 (min x (min (q-l) (q/2))) fun g =>
      let h' := min h (slotCap y E (min (x-g) d))
      trialFail W (x-g) y b δ B h' c E F l r (fastPrice q x y k l r) ||
      trialFail W (x-g) y b δ B h' c E F l r (8*trialBill q x y k l r g))

namespace SlotScan
def test (i : Fin 292) := Scan.both (Sparse.band (slots (entry i).2) 0 64) i
end SlotScan

end SquareFold.Middle
