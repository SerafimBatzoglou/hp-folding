module

public import SquareFold.TwoPeaks

/-! Derive the two-bin exclusion and the concentration test on the
same physical Y list. -/
@[expose] public section
namespace SquareFold.Large.Parts
open Middle
variable {xs ys : List ℕ} {a R T S W X Y b δ h c E F l r B C G : ℤ}

theorem max_two {a : ℤ} (p : PairLimit xs T) (len : xs.length ≤ 2)
    (x : Parts xs a) (small : a ≤ T) : (xs.sum:ℤ) ≤ T ∨ xs = [] := by
  cases xs with
  | nil => exact Or.inr rfl
  | cons i tail =>
    left
    have := x.cap i List.mem_cons_self
    cases tail with
    | nil => simp; omega
    | cons j tail =>
      have := (List.pairwise_cons.mp p).1 j List.mem_cons_self
      have e : tail = [] := List.length_eq_zero_iff.mp (by simp only [List.length_cons] at len; omega)
      simp [e]
      omega

def colJ (a Y : ℤ) := if (Y = 17 ∧ 31 ≤ a) ∨ (Y = 16 ∧ 31 ≤ a) then (7:ℤ) else 8
def colHigh (W a Y c : ℤ) := W ≤ 25 ∧
  ((Y = 17 ∧ 30 ≤ a) ∨ (Y = 16 ∧ 31 ≤ a) ∨ (Y = 15 ∧ 32 ≤ a)) ∧ c ≤ 2*colJ a Y

theorem tight_pair_accept (x : Parts xs h) (y : Parts ys c)
    (e : E ≤ (xs.sum:ℤ)) (f : F ≤ (ys.sum:ℤ))
    (ordinary : 2*(runPairs xs ys:ℤ) + 2*xs.length*(ys.length:ℤ) + δ ≤ B)
    (posted : G + 2*(runPairs xs ys:ℤ) - min (xs.length:ℤ) S*(ys.length:ℤ) ≤ B)
    (three : W ≤ 25 → xs.length = 3 →
      (Y = 15 → 32 ≤ a → E ≤ X+20) ∧ (Y = 16 → 31 ≤ a → E ≤ X+17))
    (rounded : R + 2*(runPairs xs ys:ℤ) - 2*xs.length*(ys.length:ℤ) ≤ B)
    (limit : PairLimit xs T)
    (gap : (ys.length:ℤ) ≤ xs.length+l+r)
    (rev : (xs.length:ℤ) ≤ ys.length+b-(F+1)/2)
    (ky : Y ≤ b)
    (cols : colHigh W a Y c → PairLimit ys (2*colJ a Y+b-Y))
    (charge : C ≤ 8*G) :
    tightTurnFail a R T S W X Y b δ B h c E F l r C = false := by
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
  · obtain ⟨len,low⟩ := of_decide_eq_true bad
    obtain ⟨t,u,v,fit,_⟩ := x.peak_minimum y limit e f (by omega)
    rw [show (xs.length:ℤ)-1 = 1 by omega,one_mul] at fit
    omega
  · obtain ⟨size,len,low⟩ := of_decide_eq_true bad
    obtain ⟨i,j⟩ := three size (by omega)
    rcases low with ⟨y',t,z⟩|⟨y',t,z⟩
    · exact z.not_ge (i y' t)
    exact z.not_ge (j y' t)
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
  · obtain ⟨ok,high,len⟩ := of_decide_eq_true few
    have small : c ≤ 2*colJ a Y+b-Y := by
      have cc : colHigh W a Y c := ok
      have := cc.2.2
      omega
    rcases max_two (cols ok) (by omega) y small with lt|rfl
    · exact high.not_ge (f.trans lt)
    simp only [List.sum_nil,Nat.cast_zero] at f
    omega
  rcases Bool.or_eq_true_iff.mp more with quick|full
  · exact safe _ (x.peel_minimum y e f) (of_decide_eq_true quick)
  obtain ⟨t,lo,hi,fit,cost,both⟩ := x.peak_both y limit e f (by omega) (by omega)
  rcases Bool.or_eq_true_iff.mp (between full lo hi) with first|two
  · rcases Bool.or_eq_true_iff.mp first with bad|bad
    · exact (of_decide_eq_true bad).not_ge fit
    exact safe _ cost (of_decide_eq_true bad)
  obtain ⟨ok,test⟩ := Bool.and_eq_true_iff.mp two
  have testOK := of_decide_eq_true ok
  obtain ⟨i,l',h',bound,pay⟩ := both _ (cols testOK)
  rcases Bool.or_eq_true_iff.mp (between test l' h') with bad|bad
  · exact (of_decide_eq_true bad).not_ge bound
  exact safe _ pay (of_decide_eq_true bad)

end SquareFold.Large.Parts
