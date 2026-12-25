module

public import SquareFold.Reduction
public import SquareFold.Tiny

/-! Which nontrivial interval certificates remain after the fan search? -/
@[expose] public section
namespace SquareFold
open SquareHP

/-- Required number of contacts at the uniform degree bound. -/
def rungTarget (m : ℕ) := (3*(2*m+2)+7)/8

/-- The only small words for which the blanket target needs adjustment
are the nearly balanced words with 3 to 6 H's in the minority. -/
def IntervalProof (interval : (w : Word) → Fold w) : Prop :=
  (∀ w, 3 ≤ lo w → lo w ≤ 6 → hi w ≤ lo w+1 →
    ∀ g : Fold w, 3*g.score ≤ 8*(interval w).score) ∧
  (∀ w, 3 ≤ lo w → lo w ≤ 6 → lo w+2 ≤ hi w →
    rungTarget (lo w) ≤ (interval w).score) ∧
  (∀ w, 7 ≤ lo w → rungTarget (min (lo w) 26) ≤ (interval w).score)

def smallSearch (interval : (w : Word) → Fold w) (w : Word) :=
  if lo w ≤ 2 then Fan.search w else interval w

theorem small_guarantee {interval : (w : Word) → Fold w} (h : IntervalProof interval)
    (w : Word) (l : lo w ≤ 25) : 3*optimum w ≤ 8*(smallSearch interval w).score := by
  unfold smallSearch
  split
  · exact Fan.guarantee_optimum w ‹_›
  rename_i ht
  by_cases small : lo w ≤ 6 ∧ hi w ≤ lo w+1
  · exact h.1 w (by omega) small.1 small.2 (best_exists w).choose
  have b : optimum w ≤ 2*lo w+2 := by
    have d := (optimum_bound w).trans (budget_le w)
    unfold cap at d
    split at d <;> omega
  have t : rungTarget (lo w) ≤ (interval w).score := by
    by_cases k : lo w ≤ 6
    · exact h.2.1 w (by omega) k (by omega)
    simpa only [min_eq_left (show lo w ≤ 26 by omega)] using h.2.2 w (by omega)
  unfold rungTarget at t
  omega

theorem small_absolute {interval : (w : Word) → Fold w} (h : IntervalProof interval)
    (w : Word) (l : 26 ≤ lo w) : 21 ≤ (smallSearch interval w).score := by
  rw [smallSearch,ite_eq_right (show ¬lo w ≤ 2 by omega)]
  have t := h.2.2 w (by omega)
  rw [min_eq_right l] at t
  exact t

def makePlans (interval : (w : Word) → Fold w)
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w) : Plans :=
  ⟨smallSearch interval,middle,large⟩

theorem small_of_interval {interval : (w : Word) → Fold w} (h : IntervalProof interval)
    (middle : (w : Word) → ℕ → Fold w) (large : (w : Word) → Fold w) :
    (makePlans interval middle large).Small :=
  ⟨small_guarantee h,small_absolute h⟩

end SquareFold
