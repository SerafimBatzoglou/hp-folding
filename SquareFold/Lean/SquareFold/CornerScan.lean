module

public import SquareFold.ExactMarkScan

/-! Evaluate the two lower bounds on the overlap term separately
and minimize each bilinear expression on its rectangle. -/
@[expose] public section
namespace SquareFold.Middle

def cornerMin (a b C D : ℤ) :=
  min (min 0 (a*C)) (min (b*D) (a*C+b*D+2*C*D))

def cornerBill (q l r n m f g : ℤ) :=
  let A := l-n
  let B := r-m
  let I := q-2*f-A
  let J := q-2*g-B
  let C := min r I
  let D := min l J
  let base := (q-f)*(q-g)+f*g+A*(q-g-J)+f*B-3*q+2*f+2*g+I+J-min (f-n) (g-m)
  base + max (I+cornerMin (r-J-2) (l-I-1) C D) (J+cornerMin (r-J-1) (l-I-2) C D)

def cornerExtra (q x y k l r m f g u : ℤ) :=
  Units.Bonus.spare u (max 0 (y-q+g)) +
    Units.Bonus.spare (max 0 (x-q+f+l-u)) (max m (r-k))

def leastOver (a b : ℤ) (p : ℤ → ℤ) := leastTo (fun i => p (a+i)) (b-a).toNat

def cornerPrice (q x y k l r : ℤ) :=
  let t := min (q-max l r) x
  leastTo (fun n =>
    leastOver n (min x (min (q-r) ((q-l+n)/2))) fun f =>
      leastTo (fun m =>
        leastOver m (min x (min (q-l) ((q-r+m)/2))) fun g =>
          cornerBill q l r n m f g +
            leastOver n x (cornerExtra q x y k l r m f g)) (min t r).toNat) (min t l).toNat

def corners (W : ℤ) : ChargeTest := fun q x y k B H M l r E F =>
  exactMarks W q x y k B H M l r E F ||
    let a := E+q+r-x
    let h := retained W x y H q l
    let c := balanced W a (F+q+l) x k M
    let δ := max 0 (a+(y+k)-(a-x)*k)
    swingFail W x y δ B h c E F l r (8*cornerPrice q x y k l r)

namespace CornerScan
def test (i : Fin 292) := Scan.both (Sparse.band (corners (entry i).2) 0 64) i
end CornerScan
end SquareFold.Middle
