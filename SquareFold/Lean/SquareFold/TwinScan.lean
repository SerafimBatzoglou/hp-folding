module

public import SquareFold.SwingScan

/-! Keep both long-mark counts. A fully marked double forces
a non-long mark in the opposite direction. -/
@[expose] public section
namespace SquareFold.Middle

def leastTo (g : ℤ → ℤ) : ℕ → ℤ
  | 0 => g 0
  | n+1 => min (g (n+1)) (leastTo g n)

theorem leastTo_le {g : ℤ → ℤ} {j : ℤ} {n : ℕ} (lo : 0 ≤ j) (hi : j ≤ n) :
    leastTo g n ≤ g j := by
  induction n with
  | zero => rw [leastTo,show j = 0 by omega]
  | succ n ih =>
    rw [leastTo]
    by_cases h : j ≤ n
    · exact (min_le_right _ _).trans (ih h)
    rw [show j = (n:ℤ)+1 by omega]
    exact min_le_left _ _

def twinCore (q l r f A B : ℤ) :=
  4*(q^2-q)-8*(q-max l r)+firstCoeff q l r*A+secondCoeff q l r*B+
    8*max 0 (max (q-2*f-A) (2*l-q-B))

def twinRow (q x y k l r f u : ℤ) :=
  let A := max 0 (max (l-min u f) (l+max l r-q))
  let B := max 0 (r+max l r-q)
  let left := Units.Bonus.spare u (max 0 (y-q))
  let right := Units.Bonus.spare (max 0 (x-q+f+l-u)) (max 0 (r-k))
  twinCore q l r f A B + 8*(left+right)

def twinPrice (q x y k l r : ℤ) :=
  if 7 ≤ q ∧ 2 ≤ l ∧ 2 ≤ r then
    leastTo (fun f => leastTo (twinRow q x y k l r f) x.toNat) (q/2).toNat
  else 4*(q^2-3*q)

def twins (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  twoRuns W q x y k B H M l r E F ||
    let a := E+q+r-x
    let h := retained W x y H q l
    let c := balanced W a (F+q+l) x k M
    let δ := max 0 (a+(y+k)-(a-x)*k)
    swingFail W x y δ B h c E F l r (twinPrice q x y k l r)

namespace TwinScan
def test (i : Fin 292) := Scan.both (Sparse.band (twins (entry i).2) 0 64) i
end TwinScan
end SquareFold.Middle
