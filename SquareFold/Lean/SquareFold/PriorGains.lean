module

public import SquareFold.PriorAsk

/-! Sum the actual window gains on both priorities. This proves
both counting fields of the directed comparison. -/
@[expose] public section
namespace SquareFold.Prior
open SquareHP Alignment SquareFold.Units

theorem prize_total (S T : Finset ℤ) (R U : ReadingZ) :
    tally (windows R) (early S) * (U.size-U.b) +
      (R.size-R.b) * tally (windows U) (early T) +
      tally (windows R) (weight S R) * tally (windows U) (weight T U) ≤
      cross (windows R) (windows U) (ask S T R U false) +
      cross (windows R) (windows U) (ask S T R U true) := by
  have h : cross (windows R) (windows U) (fun x y =>
      early S x * twoY U y.1 + twoY R x.1 * early T y + weight S R x * weight T U y) ≤
      cross (windows R) (windows U) (fun x y =>
        ask S T R U false x y + ask S T R U true x y) :=
    tally_mono fun x i => tally_mono fun y j => both_priorities S T R U x y (win_mem i) (win_mem j)
  simp only [cross_add,cross_mul,now_sum,two_sum] at h
  exact h

variable {w : Word} {A B : Finset (Idx w)} (d : Disjoint A B) (h : units B < units A)

theorem gain_total :
    lateMinimum d h (earlyCount d h false) (earlyCount d h true) ≤
      total d h false (rule d h) + total d h true (rule d h) := by
  have e := prize_total (X false A) (X true A) (reading d h false) (reading d h true)
  obtain ⟨_,l,v⟩ := parameters d h false
  obtain ⟨_,r,z⟩ := parameters d h true
  rw [ask_total,ask_total,l,v,r,z] at e
  have t := mul_le_mul (late_bound d h false) (late_bound d h true)
    (by positivity) (le_trans (by positivity) (late_bound d h false))
  unfold lateMinimum restored earlyBound
  unfold lateWeight at t
  unfold earlyCount at *
  linarith only [e,t]

theorem counts (s : Sides A B) : Counts d h (fun _ => rule d h) :=
  ⟨⟨_,_,earlyCount_nonneg d h false,earlyCount_nonneg d h true,gain_total d h⟩,
    cap_sum d h s (allowed d h)⟩

theorem flag_of_paid {v : ℤ} (s : Sides A B) (d : Disjoint A B) (p : Joint A B v)
    (a : ∀ h : units B < units A, Paid d h (fun _ => rule d h) v) : Flag A B v :=
  flag_of_counts s d p (fun h => ⟨_,counts d h s,a h⟩)

end SquareFold.Prior
