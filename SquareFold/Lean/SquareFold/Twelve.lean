module

public import SquareFold.Ten
public import SquareFold.Compact12

/-! The twelve-minority table also suffices for the requested ratio
when the minority has size thirteen, since 69 times 28 is below 2000. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP Orbit

theorem ten {w : Word} (l : 12 ≤ lo w) : 10 ≤ (interval pick w).score := by
  have ord : lo w ≤ hi w := min_le_max
  have h := hit (w := w) (j := 0) Compact12.covered (by unfold eligible; omega) l (by omega)
  rw [need,ite_eq_right (by omega)] at h
  exact h

theorem through_twelve (w : Word) (small : lo w ≤ 12) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  by_cases le : lo w ≤ 11
  · exact through_eleven w le f
  have b := capacity f
  have h := ten (w := w) (by omega)
  rw [smallSearch,ite_eq_right (by omega)]
  unfold cap at b
  split at b <;> omega

theorem requested_thirteen (w : Word) (small : lo w ≤ 13) (f : Fold w) :
    69*f.score ≤ 200*(smallSearch (interval pick) w).score := by
  by_cases le : lo w ≤ 12
  · have := through_twelve w le f
    omega
  have b := capacity f
  have h := ten (w := w) (by omega)
  rw [smallSearch,ite_eq_right (by omega)]
  unfold cap at b
  split at b <;> omega

def Later (a : ℕ) : Prop := ∀ m, a ≤ m → m ≤ 26 →
    rungTarget (m-1) < rungTarget m → Covered m

theorem Later.step {a : ℕ} (h : Covered a) (t : Later (a+1)) : Later a := by
  intro m l u j
  rcases l.eq_or_lt with rfl|lt
  · exact h
  exact t _ lt u j

theorem tail_of_later (h : Later 13) : Tail := Later.step Compact12.covered h

end SquareFold.Circle.Search
