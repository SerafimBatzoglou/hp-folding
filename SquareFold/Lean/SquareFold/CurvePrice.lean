module

public import SquareFold.CurveProducts

/-! A bound on the same physical credit for each possible f. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem curve_simple (s t : Finset ℤ) {q x y k d e : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (dp : 0 ≤ d) (ep : 0 ≤ e) (dense : q+2 ≤ y) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    firstPayment d q y l + e*max 0 (2*r-q) +
      8*spare (max 0 (x-q+p.f)) (max 0 (r-k)) ≤
      d*p.A+e*p.B+8*supplement s t := by
  intro p l r
  have a := first_paid s t eq num dp dense
  have left : max 0 (x-q+p.f) ≤ ((freeD s t).card:ℤ) := by
    rw [eq,nx]
    exact max_le (by omega) (free_count _ _)
  have right : max 0 (r-k) ≤ ((longD t s).card:ℤ) := by
    rw [sing]
    exact max_le (by omega) ((le_max_right _ _).trans (long_count t s))
  have v := spare_le (le_max_left _ _) (le_max_left _ _) left right
  have w := spare_le (show 0 ≤ longFloor s t by unfold longFloor; omega)
    (le_max_left _ _ : 0 ≤ freeFloor t s) (long_count _ _)
    (max_le (by omega) (free_count t s))
  have mg : p.m ≤ p.g := Int.ofNat_le.mpr (long_le _ _)
  have sy : 2*p.g+p.d+p.j+p.B = q := by rw [eq]; exact p.sizeY
  have := p.hd
  have := p.hj
  have := p.hb
  have b := mul_le_mul_of_nonneg_left (show max 0 (2*r-q) ≤ p.B by unfold r; omega) ep
  unfold supplement
  dsimp only at a
  change firstPayment d q y l ≤ d*p.A+8*spare (longFloor s t) (freeFloor t s) at a
  unfold freeFloor at a
  linarith only [a,b,v,w]

theorem curve_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (big : 7 ≤ q) (dense : q+2 ≤ y) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    0 ≤ p.f ∧ 2*p.f ≤ q ∧ (2 ≤ r →
      curveCost q x y k l r p.f ≤ 8*(p.credit+supplement s t)) := by
  subst q
  intro p l r
  let q : ℤ := (marks s t).card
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
  have := p.ha
  have := p.hb
  change 7 ≤ q at big
  have dx : 0 ≤ firstCoeff q l r := by unfold firstCoeff l; split <;> omega
  have dy : 0 ≤ secondCoeff q l r := by unfold secondCoeff r; split <;> omega
  refine ⟨p.hf,by unfold q at *; omega,fun many => ?_⟩
  have base := p.curved_price many
  let d := firstCoeff q l r
  let e := secondCoeff q l r
  have more : curveExtra q x y k l r p.f ≤ d*p.A+e*p.B+8*supplement s t := by
    have a := curve_simple s t rfl num nx sing dx dy dense
    unfold curveExtra
    dsimp only
    split
    · rename_i h
      exact max_le a (curve_shared s t rfl num nx sing dx dy h.1 h.2.1 h.2.2.1)
    exact a
  unfold curveCost
  dsimp only at base
  unfold d e l r q at *
  linarith only [base,more]

end SquareFold.Units.Bonus
