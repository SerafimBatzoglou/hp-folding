module

public import SquareFold.TradeCounts

/-! Combine the two slopes with the retained matrix charge. -/
@[expose] public section
namespace SquareFold.Middle

def tradeCost (q x y k l r : ℤ) :=
  let base := spareCost q x y k l r
  if k+1 ≤ r then
    let w := min (firstCoeff q l r) (8*(y-q-1))
    let z := min w (8*(r-k-1))
    max base (4*(q^2-q)-8*(q-max l r)+(4*q-12-r)*max 0 (2*r-q)
      + w*(l-1) + z*(x-q+l-1)-16)
  else base

end SquareFold.Middle
namespace SquareFold.Units.Bonus
open Middle

theorem trade_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    tradeCost q x y k (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit + supplement s t) := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  have base : spareCost q x y k l r ≤ 8*(p.credit + supplement s t) :=
    (spare_price s t rfl num nx sing big dense).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl (floor_le _ _)) (by decide))
  change tradeCost q x y k l r ≤ _
  unfold tradeCost
  dsimp only
  split
  case isFalse => exact base
  rename_i many
  apply max_le base
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sx : 2*p.f+p.c+p.i+p.A = q := p.sizeX
  have sy : 2*p.g+p.d+p.j+p.B = q := p.sizeY
  have := p.hf
  have := p.hg
  have := p.hc
  have := p.hd
  have := p.hi
  have := p.hj
  have := p.hb
  have dx : 0 ≤ firstCoeff q l r := by unfold firstCoeff l q; split <;> unfold q at sx <;> omega
  have dy : 0 ≤ 4*q-12-r := by unfold r q at *; omega
  have yb := mul_le_mul_of_nonneg_left (show max 0 (2*r-q) ≤ p.B by unfold r; omega) dy
  let w := min (firstCoeff q l r) (8*(y-q-1))
  let z := min w (8*(r-k-1))
  have h := trade_bonus s t (q := q) rfl num nx sing
    (show 0 ≤ z by unfold z w q at *; omega) (min_le_left _ _) (min_le_left _ _)
    (min_le_right _ _) (min_le_right _ _)
  have m := p.residual
  have zero := le_max_left 0 (q-2*p.f-p.A-1)
  unfold l r q at *
  linarith only [h,m,zero,yb]

end SquareFold.Units.Bonus
