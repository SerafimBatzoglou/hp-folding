module

public import SquareFold.CountScan

/-! Use that a nonempty integer product beyond the first column
can cover the unit lost by the real linear estimate. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem flat_line {a b s : ℤ} (lo : 0 ≤ s)
    (hi : s+8 ≤ 8*(b-1)) : s*(a-1) ≤ 8*spare a b := by
  by_cases one : a ≤ 1
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos lo (by omega))
      (mul_nonneg (by decide) (le_max_left _ _))
  have v := mul_le_mul_of_nonneg_right hi (show 0 ≤ a-1 by omega)
  unfold spare
  linarith only [v,show 2 ≤ a by omega,le_max_right 0 (a*b-a-b)]

theorem curve_pos {q l r f : ℤ} (many : 2 ≤ r) : 0 ≤ curvature q l r f := by
  let a := max 0 (q-2*f-l)
  let t := min (max 0 (a-l)) (2*r-4)
  change 0 ≤ 8*a+t*(2*(a-l)-t)
  apply add_nonneg (by unfold a; omega)
  by_cases z : a ≤ l
  · have e : t = 0 := by unfold t; omega
    rw [e,zero_mul]
  exact mul_nonneg (by unfold t; omega) (by unfold t; omega)

theorem flat_price (s t : Finset ℤ) {q x y k : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    flatReady q y k l r →
    flatCost q x k l r ≤ 8*(p.credit+supplement s t) := by
  intro p l r ok
  let d := firstCoeff q l r
  let e := secondCoeff q l r
  let h := x-q+l-2
  let o := max 0 (d-8*(r-k-1))
  let z := 8*(r-min k p.B-1)
  obtain ⟨many,kp,kr,dp,ep,steep⟩ := ok
  change 0 ≤ d at dp
  change d+8*r ≤ _ at steep
  have op : 0 ≤ o := le_max_left _ _
  have zp : 0 ≤ z := by unfold z; omega
  have right : r-min k p.B ≤ ((longD t s).card:ℤ) := by
    have a : r-k ≤ ((longD t s).card:ℤ) := by
      rw [sing]
      exact (le_max_right _ _).trans (long_count t s)
    have b : p.m ≤ ((longD t s).card:ℤ) :=
      Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub t s))
    unfold r at *
    omega
  have left : y-q ≤ ((freeD t s).card:ℤ) := by
    have a := free_count t s
    rw [marks_symm t s] at a
    omega
  have a := flat_line (a := (longD s t).card) (b := (freeD t s).card)
    (add_nonneg op zp) (by unfold o z; have := p.hb; omega)
  have b := trade_line (a := (freeD s t).card) (b := (longD t s).card)
    (by omega) zp (by unfold z; omega)
  have n : p.n ≤ ((longD s t).card:ℤ) := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have j : x-q+p.f+l ≤ ((freeD s t).card:ℤ) + (longD s t).card := by
    rw [eq,nx]
    exact joint_count s t
  have nf : p.n ≤ p.f := Int.ofNat_le.mpr (long_le _ _)
  have c : d*l-o+z*h-8 ≤ d*p.A+8*supplement s t := by
    have m := mul_le_mul_of_nonneg_right (show d ≤ z+o by unfold z o; omega) p.hn
    have na := mul_le_mul_of_nonneg_left n op
    have fb := mul_le_mul_of_nonneg_left nf zp
    have jz := mul_le_mul_of_nonneg_left j zp
    unfold h l supplement at *
    linarith only [m,na,fb,a,b,jz]
  have endpt := endpoint (r := r) (h := h) (k := k) (e := e) ep p.hb
  have paid : 4*(q^2-q)-8*(q-max l r)+d*p.A+e*p.B+curvature q l r p.f ≤ 8*p.credit := by
    unfold d e
    rw [eq]
    exact p.curved_price many
  have pos := curve_pos (q := q) (f := p.f) (l := l) many
  unfold flatCost
  unfold z o h d e at *
  dsimp only
  linarith only [endpt,paid,c,pos]

end SquareFold.Units.Bonus
