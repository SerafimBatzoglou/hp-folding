module
public import TriAPX.PocketInsert

/-! Obtain the sweep and its unconditional lower bound on the
number of letters from the literal inequalities of Section 5. -/
@[expose] public section
namespace TriAPX.Slots.GuardScale
variable {k : ℕ} {S : GuardScale k}

structure Window (S : GuardScale k) where
  m : ℤ
  l : ℤ
  b : ℤ
  H : ℤ
  mid : 2*m = S.R
  west : 10000*(m-l) < S.R
  east : 10000*(b-m) < S.R
  before : l < m-2*S.K
  after : m+2*S.K < b
  even : H%2 = 0
  high : 2 ≤ H
  low : 10000*H < S.R
  space : 10*(H*(b-l+1)) ≤ S.E*S.R

namespace Window
variable (W : S.Window)

theorem margins : 2 ≤ W.l ∧ W.l ≤ W.b ∧ W.b < S.R-1 ∧ W.H+2 ≤ S.R-1 ∧ S.K ≤ S.R-1 := by
  have := W.mid
  have := W.west
  have := W.east
  have := W.before
  have := W.after
  have := W.high
  have := W.low
  have := S.ample
  have := S.scales
  have := S.reserve
  omega

variable {c : ℤ} (pos : 0 < c) (cap : c ≤ S.K)

def pocket : Pocket where
  r := S.R-1
  l := W.l
  b := W.b
  H := W.H
  c := c
  left := W.margins.1
  order := W.margins.2.1
  right := W.margins.2.2.1
  high := W.high
  low := W.margins.2.2.2.1
  even := W.even
  endPos := pos
  endFit := cap.trans W.margins.2.2.2.2

theorem payload : 3*S.R^2-S.E*S.R < (W.pocket pos cap).path.len+1 :=
  (W.pocket pos cap).mass (by change S.R = S.R-1+1; omega) S.scales.1 W.space

theorem filled (I : (W.pocket pos cap).Insert) :
    3*S.R^2-S.E*S.R < I.reading.len :=
  I.mass (by change S.R = S.R-1+1; omega) S.scales.1 W.space

def plain {a : ℤ} (ax : 0 < a) (fit : a ≤ S.K) : (W.pocket pos cap).Insert :=
  (W.pocket pos cap).straight (x := W.m+a)
    (by change W.l ≤ _; have := W.before; omega)
    (by change _ ≤ W.b; have := W.after; omega)

end Window
end TriAPX.Slots.GuardScale
