module

public import SquareFold.SparseScan

/-! Fix both positive part counts before concentrating the peeled parts.
Pay for long doubles by sharing the first slope with the full pairs. -/
@[expose] public section
namespace SquareFold.Middle
open Large

def flatCost (q x k l r : ℤ) :=
  let d := firstCoeff q l r
  let e := secondCoeff q l r
  let h := x-q+l-2
  4*(q^2-q)-8*(q-max l r) + d*l - max 0 (d-8*(r-k-1)) +
    min (e*k+8*(r-k-1)*h) (8*(r-1)*h) - 8

def flatReady (q y k l r : ℤ) : Prop :=
  2 ≤ r ∧ 0 ≤ k ∧ k < r ∧ 0 ≤ firstCoeff q l r ∧ 0 ≤ secondCoeff q l r ∧
    firstCoeff q l r + 8*r ≤ 8*(y-q-1)

instance (q y k l r : ℤ) : Decidable (flatReady q y k l r) := by
  unfold flatReady
  infer_instance

def countFail (B h c E F l r C : ℤ) : Bool :=
  let z := minimumPairs E F h c
  let t := B/2-z
  let p := (E+h-1)/h
  let u := (F+c-1)/c
  decide (h ≥ 2 ∧ c ≥ 2 ∧ E ≥ 1 ∧ F ≥ 1) &&
  allBetween p (t/u) fun P =>
    allBetween u (min (P+l+r) (t/P)) fun Q =>
      let a := minimumPairs (E-P) (F-Q) (h-1) (c-1)
      decide (8*B < C + 8*(P*Q+2*a) ∨ B < 4*P*Q+2*a)

def counted (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  let h := retained W x y H q l
  let c := balanced W (E+q+r-x) (F+q+l) x k M
  let bad := countFail B h c E F l r
  if sparse W q x y k B H M l r E F then true else if 7 ≤ q then
    (decide (flatReady q y k l r) && bad (flatCost q x k l r)) ||
      (decide (q+2 ≤ y) && bad (splitCost q x y k l r))
  else false


namespace Count
def test (i : Fin 292) := Scan.both (Sparse.band (counted (entry i).2) 0 64) i
end Count
end SquareFold.Middle
