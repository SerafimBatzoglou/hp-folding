module

public import SquareFold.Twelve
public import SquareFold.Complete13

@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP Orbit

theorem eleven {w : Word} (l : 13 ≤ lo w) : 11 ≤ (interval pick w).score := by
  have ord : lo w ≤ hi w := min_le_max
  have h := hit (w := w) (j := 0) Compact13.full (by unfold eligible; omega) l (by omega)
  rw [need,ite_eq_right (by omega)] at h
  exact h

theorem through_thirteen (w : Word) (small : lo w ≤ 13) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score := by
  by_cases le : lo w ≤ 12
  · exact through_twelve w le f
  have b := capacity f
  have h := eleven (w := w) (by omega)
  rw [smallSearch,ite_eq_right (by omega)]
  unfold cap at b
  split at b <;> omega

theorem requested_fourteen (w : Word) (small : lo w ≤ 14) (f : Fold w) :
    69*f.score ≤ 200*(smallSearch (interval pick) w).score := by
  by_cases le : lo w ≤ 13
  · exact requested_thirteen w le f
  have b := capacity f
  have h := eleven (w := w) (by omega)
  rw [smallSearch,ite_eq_right (by omega)]
  unfold cap at b
  split at b <;> omega

theorem later_fourteen (h : Later 14) : Later 13 := Later.step Compact13.full h

end SquareFold.Circle.Search
