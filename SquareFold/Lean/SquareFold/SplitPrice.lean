module

public import SquareFold.TradePrice

/-! A long first mark on Y either pays directly in the matrix or
is on a fully marked long double. Take the less expensive option. -/
@[expose] public section
namespace SquareFold.Middle

def splitCost (q x y k l r : ℤ) :=
  let base := tradeCost q x y k l r
  let h := x-q+l-1
  if 0 ≤ h ∧ 1 ≤ r then
    let w := min (firstCoeff q l r) (8*(y-q-1))
    max base (4*(q^2-q)-8*(q-max l r) + w*(l-1) - 16 +
      min (w*h) (min (8*h) (4*q-12-r)*(r-1)))
  else base

theorem split_bound {h w e B m : ℤ} (hp : 0 ≤ h) (ep : 0 ≤ e) (bp : 0 ≤ B) :
    min (w*h) (min (8*h) e*(B+m-1)) ≤
      e*B + min w (max 0 (8*(m-1)))*h := by
  rcases le_total w (max 0 (8*(m-1))) with lo|hi
  · rw [min_eq_left lo]
    exact (min_le_left _ _).trans (le_add_of_nonneg_left (mul_nonneg ep bp))
  rw [min_eq_right hi]
  apply le_trans (min_le_right _ _)
  have b := mul_le_mul_of_nonneg_right (min_le_right (8*h) e) bp
  have u := le_max_left 0 (8*(m-1))
  have z := mul_le_mul_of_nonneg_left (le_max_right 0 (8*(m-1))) hp
  by_cases sm : m ≤ 1
  · linarith only [b,mul_nonpos_of_nonneg_of_nonpos
      (le_min (by omega : 0 ≤ 8*h) ep) (show m-1 ≤ 0 by omega),mul_nonneg u hp]
  linarith only [b,z,mul_le_mul_of_nonneg_right (min_le_left (8*h) e)
    (show 0 ≤ m-1 by omega)]

end SquareFold.Middle
namespace SquareFold.Units.Bonus
open Middle

theorem split_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    splitCost q x y k (p.A+p.n) (p.B+p.m) ≤ 8*(p.credit + supplement s t) := by
  subst q
  intro p
  let q : ℤ := (marks s t).card
  let l := p.A+p.n
  let r := p.B+p.m
  have base : tradeCost q x y k l r ≤ 8*(p.credit + supplement s t) :=
    trade_price s t rfl num nx sing big dense
  change splitCost q x y k l r ≤ _
  unfold splitCost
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
  let w := min (firstCoeff q l r) (8*(y-q-1))
  let z := min w (max 0 (8*(p.m-1)))
  have ym : p.B+p.m-p.B ≤ ((longD t s).card:ℤ) := by
    have h : p.m ≤ ((longD t s).card:ℤ) := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub t s))
    omega
  have h := trade_given s t (q := q) rfl num nx ym
    (show 0 ≤ z by unfold z w q at *; omega) (min_le_left _ _) (min_le_left _ _)
    (min_le_right _ _) (show z ≤ max 0 (8*(p.B+p.m-p.B-1)) by unfold z; omega)
  have m := p.residual
  have zero := le_max_left 0 (q-2*p.f-p.A-1)
  have b := split_bound (w := w) (m := p.m) many.1 dy p.hb
  unfold z w l r q at *
  linarith only [h,m,b,zero]

end SquareFold.Units.Bonus
