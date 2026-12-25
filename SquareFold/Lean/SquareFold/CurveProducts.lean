module

public import SquareFold.CurveTest

/-! Keep the count of fully marked X doubles when combining
the two free products. -/
@[expose] public section
namespace SquareFold.Units.Bonus
open Middle

theorem endpoint {e k B r h : ℤ} (ep : 0 ≤ e)  (bp : 0 ≤ B) :
    min (e*k+8*(r-k-1)*h) (8*(r-1)*h) ≤
      e*B + 8*(r-min k B-1)*h := by
  rcases le_total k B with a|a
  · rw [min_eq_left a]
    exact (min_le_left _ _).trans (add_le_add (mul_le_mul_of_nonneg_left a ep) le_rfl)
  rw [min_eq_right a]
  by_cases p : e ≤ 8*h
  · apply le_trans (min_le_left _ _)
    linarith only [mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr p) (sub_nonneg.mpr a)]
  apply le_trans (min_le_right _ _)
  linarith only [mul_nonneg (show 0 ≤ e-8*h by omega) bp]

theorem curve_shared (s t : Finset ℤ) {q x y k d e : ℤ}
    (eq : q = (marks s t).card) (num : y = (pairs t).card)
    (nx : x = (pairs s).card) (sing : k = 2*(count t:ℤ)-t.card)
    (dp : 0 ≤ d) (ep : 0 ≤ e) :
    let p := matrix s t
    let l := p.A+p.n
    let r := p.B+p.m
    let h := x-q+p.f+l-2
    0 ≤ k → k < r → r ≤ y-q →
    min d (8*(y-q-r))*(l-1) +
      min (e*k+8*(r-k-1)*h) (8*(r-1)*h)-16 ≤
      d*p.A+e*p.B+8*supplement s t := by
  intro p l r h kp kr yr
  let z := 8*(r-min k p.B-1)
  let w := min d (8*(y-q-r))
  have wp : 0 ≤ w := by unfold w; omega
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
  have pos : 0 ≤ w+z := add_nonneg wp zp
  have a := trade_line (a := (longD s t).card) (b := (freeD t s).card)
    (by omega) pos (by unfold w z; have := p.hb; omega)
  have b := trade_line (a := (freeD s t).card) (b := (longD t s).card)
    (by omega) zp (by unfold z; omega)
  have n : p.n ≤ ((longD s t).card:ℤ) := Int.ofNat_le.mpr (Finset.card_le_card (longBoth_sub s t))
  have j : x-q+p.f+l ≤ ((freeD s t).card:ℤ) + (longD s t).card := by
    rw [eq,nx]
    exact joint_count s t
  have c : w*(l-1)+z*h-16 ≤ d*p.A+8*supplement s t := by
    have u := mul_le_mul_of_nonneg_right (show w ≤ d from min_le_left _ _) p.ha
    unfold h l supplement at *
    linarith only [u,a,b,mul_le_mul_of_nonneg_left n wp,mul_le_mul_of_nonneg_left j zp]
  have t' := endpoint (r := r) (h := h) (k := k) ep p.hb
  unfold z w at c
  linarith only [c,t']

end SquareFold.Units.Bonus
