module

public import SquareFold.DozenScan
public import SquareFold.ArcColumns

/-! Derive the two-bin exclusion and the concentration test on the
same physical Y list. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {a R T S W X Y b δ h c E F l r B C G : ℤ}

theorem dozen_pair_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) S*(ys.length:ℤ) ≤ B)
    (two : xs.length = 2 → W ≤ 2*Y → E ≤ X+Swing.allowance W Y)
    (three : W ≤ 24 → xs.length = 3 →
      (15 ≤ Y → E ≤ X+18) ∧ (16 ≤ Y → E ≤ X+17))
    (rounded : R + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B)
    (limit : PairLimit xs T)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2)
    (cols : W ≤ 24 → ((Y = 16 ∧ b = 17 ∧ 29 ≤ a ∧ c ≤ 11) ∨
      (Y = 15 ∧ b = 18 ∧ 30 ≤ a ∧ c ≤ 10)) →
      PairLimit ys (if Y = 16 then 15 else 18))
    (charge : C ≤ 8*G) :
    dozenFail a R T S W X Y b δ B h c E F l r C = false := by
  apply Bool.eq_false_iff.mpr
  intro scan
  obtain ⟨bounds,all⟩ := Bool.and_eq_true_iff.mp scan
  obtain ⟨hp,cp,ep,fp⟩ := of_decide_eq_true bounds
  obtain ⟨p,lp⟩ := x.min_count e hp ep
  obtain ⟨u,lu⟩ := y.min_count f cp fp
  rw [mul_assoc] at ordinary
  have cap : (xs.length:ℤ)*ys.length ≤ (B-δ)/2 - minimumPairs E F h c := by
    have := minimum_lower x y e f
    omega
  have i := between all lp ((Int.le_ediv_iff_mul_le (by omega)).mpr
    ((mul_le_mul_of_nonneg_left lu (by omega)).trans cap))
  rw [Bool.or_eq_true,Bool.or_eq_true] at i
  rcases i with (bad|bad)|pairs
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    exact low.not_ge (two (by omega) size)
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    have := three size (by omega)
    omega
  have j := between pairs (max_le lu (by omega)) (le_min gap ((Int.le_ediv_iff_mul_le (by omega)).mpr
    (by rw [mul_comm]; exact cap)))
  let P : ℤ := xs.length
  let Q : ℤ := ys.length
  have safe (z : ℤ) (lower : P*Q+z ≤ (runPairs xs ys:ℤ)) :
      ¬(B < 4*P*Q+2*z+δ ∨ B < R+2*z ∨ 8*B < C+8*(2*P*Q-min P S*Q+2*z)) := by
    rw [mul_assoc 4,mul_assoc 2]
    rw [mul_assoc 2] at rounded
    unfold P Q at *
    omega
  rcases Bool.or_eq_true_iff.mp j with few|more
  · obtain ⟨w,shape,high,len⟩ := of_decide_eq_true few
    have pair := cols w shape
    have small : c ≤ 14 := by omega
    have enough : (15:ℤ) ≤ (if Y = 16 then 15 else 18) := by split <;> decide
    have total : (ys.sum:ℤ) ≤ (if Y = 16 then 15 else 18) := by
      have cap := y.cap
      clear * - cap pair len small enough
      cases ys with
      | nil => simp only [List.sum_nil]; omega
      | cons i tail =>
        have := cap i List.mem_cons_self
        cases tail with
        | nil => simp; omega
        | cons j tail =>
          have := (List.pairwise_cons.mp pair).1 j List.mem_cons_self
          have e : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
          simp [e]
          omega
    omega
  rcases Bool.or_eq_true_iff.mp more with both|full
  · rcases Bool.or_eq_true_iff.mp both with quick|col
    · exact safe _ (x.peel_minimum y e f) (of_decide_eq_true quick)
    obtain ⟨ok,fail⟩ := Bool.and_eq_true_iff.mp col
    obtain ⟨⟨w,shape⟩,lo⟩ := of_decide_eq_true ok
    have enough : (15:ℤ) ≤ (if Y = 16 then 15 else 18) := by split <;> decide
    rw [show min c 11 = min c 14 by omega] at fail
    exact safe _ (x.pair_columns y e f (by omega) cp enough (cols w shape) lo) (of_decide_eq_true fail)
  obtain ⟨t,lo,hi,fit,cost⟩ := x.peak_minimum y limit e f (by omega)
  rcases Bool.or_eq_true_iff.mp (between full lo hi) with bad|bad
  · exact (of_decide_eq_true bad).not_ge fit
  exact safe _ cost (of_decide_eq_true bad)

end SquareFold.Large.Parts
