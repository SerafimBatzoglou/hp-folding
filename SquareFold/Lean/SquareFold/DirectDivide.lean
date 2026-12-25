module

public import SquareFold.DirectScan

/-! Separate the reductions by their actual mark population. -/
@[expose] public section
namespace SquareFold.Middle.Direct

theorem divide {b a : ℤ}
    (size : firstCapX 22 (30-a) (30-b) ≤ runCeiling 30 22 (30-a) (30-b))
    (bound : surplusCap (j 30 30 30 43 b a)/2 ≤ 16)
    (small : allBetween 0 8 (row 30 30 30 22 b a) = true)
    (h9 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 9) || row 30 30 30 22 b a 9) = true)
    (h10 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 10) || row 30 30 30 22 b a 10) = true)
    (h11 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 11) || row 30 30 30 22 b a 11) = true)
    (h12 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 12) || row 30 30 30 22 b a 12) = true)
    (h13 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 13) || row 30 30 30 22 b a 13) = true)
    (h14 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 14) || row 30 30 30 22 b a 14) = true)
    (h15 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 15) || row 30 30 30 22 b a 15) = true)
    (h16 : (decide (surplusCap (j 30 30 30 43 b a)/2 < 16) || row 30 30 30 22 b a 16) = true) :
    plain 30 30 30 22 b a = true := by
  refine Bool.or_eq_true_iff.mpr (Or.inr (Bool.and_eq_true_iff.mpr
    ⟨decide_eq_true ⟨by decide,size⟩,between_intro ?_⟩))
  intro q lo hi
  change q ≤ surplusCap (j 30 30 30 43 b a)/2 at hi
  by_cases h : q ≤ 8
  · exact between small lo h
  have split : q = 9 ∨ q = 10 ∨ q = 11 ∨ q = 12 ∨ q = 13 ∨ q = 14 ∨ q = 15 ∨ q = 16 := by omega
  rcases split with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (Bool.or_eq_true_iff.mp h9).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h10).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h11).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h12).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h13).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h14).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h15).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi
  · exact (Bool.or_eq_true_iff.mp h16).resolve_left fun bad => (of_decide_eq_true bad).not_ge hi

end SquareFold.Middle.Direct
