module

public import SquareFold.PairedScore

/-! The marked comparison can bypass all flag and incidence tests.
Use it at ties and when the denominator of the ordinary scan is nonpositive. -/
@[expose] public section
namespace SquareFold.Middle.Direct
def trial (m N L W b a : ℤ) (q l r : ℤ) :=
  let J := j m N L (2*W-1) b a
  let I := q-max l r
  let H := firstCapX W (N-a) (L-b)
  let M := runCeiling m W (N-a) (L-b)
  let R := min (24*q-3*J-6*I) (48*q-3*J-12*(m-M)-18*I)
  let G := if M < m-2*q+I then min R (16*q-2*J-4*I) else R
  decide (G < q^2-3*q ∨ (7 ≤ q ∧ (G+6*I < q^2+q ∨ 4*(G+6*I) < 4*(q^2+q)+(3*q-20)*(q-2*I)))) ||
    returns W q (N-a) (L-b) (2*b-L) (4*q+2*m-J) H M l r (N-q-r) (L-q-l)

def row (m N L W b a q : ℤ) :=
  let J := j m N L (2*W-1) b a
  let M := runCeiling m W (N-a) (L-b)
  let z := q-priorityI m M J q
  decide (priorityR m M J q < q^2-3*q ∨ (7 ≤ q ∧ 24*q-3*J < q^2+q)) ||
    allBetween 0 z fun l => allBetween 0 z fun r => trial m N L W b a q l r

def plain (m N L W b a : ℤ) : Bool :=
  let J := j m N L (2*W-1) b a
  decide (529 < 12*J) ||
    (decide (W ≤ m ∧ firstCapX W (N-a) (L-b) ≤ runCeiling m W (N-a) (L-b)) &&
    allBetween 0 (surplusCap J/2) (row m N L W b a))

def outer (m N L W : ℤ) : Bool :=
  allBetween ((L+1)/2) L fun b =>
    allBetween (max b ((N+1)/2)) N fun a =>
      decide (b < a ∧ b < W) || plain m N L W b a

end SquareFold.Middle.Direct
