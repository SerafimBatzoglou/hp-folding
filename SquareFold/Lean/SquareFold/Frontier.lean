module

public import SquareFold.Prefix
public import SquareFold.Balanced7
public import SquareFold.Balanced8
public import SquareFold.Balanced9

/-! The unconditional score comparison at the checked frontier. -/
@[expose] public section
namespace SquareFold.Circle.Search
open SquareHP Orbit

theorem prefix_nine : Prefix 9 :=
  Prefix.more (Prefix.more (Prefix.more prefix_six Balanced7.covered)
    Balanced8.covered) Balanced9.covered

theorem through_nine (w : Word) (small : lo w ≤ 9) (f : Fold w) :
    3*f.score ≤ 8*(smallSearch (interval pick) w).score :=
  prefix_nine.guarantee w small (by omega) f

/-- Even with arbitrarily many additional H sites, nine from each
parity suffice to give the absolute score eight. -/
theorem eight {w : Word} (l : 9 ≤ lo w) : 8 ≤ (interval pick w).score := by
  have ord : lo w ≤ hi w := min_le_max
  have h := hit (w := w) (j := 0) Balanced9.covered (by unfold eligible; omega) l (by omega)
  rw [need,ite_eq_right (by omega)] at h
  exact h

end SquareFold.Circle.Search
