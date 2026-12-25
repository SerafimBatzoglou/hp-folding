module

public import SquareFold.MixedScan

/-! Evaluate each of the three lower bounds at the actual pair
of lengths. Both excess budgets apply to these same lists. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {R T S b δ h c E F l r B C G u k : ℤ} {H K : ℕ}

theorem mixed_accept {a v : ℤ} (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) S*(ys.length:ℤ) ≤ B)
    (rounded : R + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B)
    (limit : PairLimit xs T)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2)
    (xpos : 0 < H) (ypos : 0 < K)
    (left : ((excess H xs).sum:ℤ) ≤ u) (right : ((excess K ys).sum:ℤ) ≤ k)
    (opp : yEx a b v F ys.length = false) (charge : C ≤ 8*G) :
    mixedFail a v R T S b δ B E F l r C h c H K u k = false := by
  obtain ⟨xe,ye,val⟩ := x.shared_estimate y e f xpos ypos left right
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
  rcases Bool.or_eq_true_iff.mp i with bad|pairs
  · rcases of_decide_eq_true bad with ⟨len,low⟩|lt
    · obtain ⟨t,_,_,fit,_⟩ := x.peak_minimum y limit e f (by omega)
      rw [show (xs.length:ℤ)-1 = 1 by omega,one_mul] at fit
      omega
    exact lt.not_ge xe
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
  rcases Bool.or_eq_true_iff.mp j with a|full
  · rcases Bool.or_eq_true_iff.mp a with a|more
    · rcases Bool.or_eq_true_iff.mp a with few|quick
      · rcases Bool.or_eq_true_iff.mp few with ex|few
        · exact Bool.noConfusion (opp.symm.trans ex)
        exact (of_decide_eq_true few).not_ge ye
      exact safe _ (x.peel_minimum y e f) (of_decide_eq_true quick)
    exact safe _ val (of_decide_eq_true more)
  obtain ⟨t,lo,hi,fit,cost⟩ := x.peak_minimum y limit e f (by omega)
  rcases Bool.or_eq_true_iff.mp (between full lo hi) with bad|bad
  · exact (of_decide_eq_true bad).not_ge fit
  exact safe _ cost (of_decide_eq_true bad)

end SquareFold.Large.Parts
