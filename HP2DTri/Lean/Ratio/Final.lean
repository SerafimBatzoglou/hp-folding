module
public import Ratio.Generated.Chain71

/-! Both T13 bounds for one polynomial-time solver on all binary words. -/
@[expose] public section
namespace Ratio

/-- All nonempty gap words in the short range have a sufficient plan. -/
theorem certificateB (w : Flags) (ne : w ≠ []) (h : w.length ≤ 71) : ShortPlan w :=
  Band.complete71.paid w ne h

theorem twoThirds : TwoThirds :=
  Band.exact_of_71 Band.complete71

/-- The same result stated directly in terms of the unrestricted optimum. -/
theorem t13 :
    ∃ solve : (w : Word) → Fold w, Timed solve ∧
      ∀ w, 2 * optimum w ≤ 3 * (solve w).score ∧
        5 * optimum w ≤ 7 * (solve w).score + 39 :=
  against_optimum.mp twoThirds

end Ratio
