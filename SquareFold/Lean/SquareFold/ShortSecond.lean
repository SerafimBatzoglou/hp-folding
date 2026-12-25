module

public import SquareFold.ShortFirst
public import SquareFold.Short17W13

/-! Thirteen contacts are sufficient through budget 37. -/
@[expose] public section
namespace SquareFold
open SquareHP

theorem Circle.Short.through37 : Circle.Short.Through 37 :=
  Circle.Short.extend Circle.Short.through34 Circle.Orbit.Short17W13.covered (by decide)
    (by decide) (by decide) (by decide)

theorem verified37 :
    ∃ p : Plans, p.WithMixed ∧ ∀ w, (budget w ≤ 37 ∨ 62 ≤ budget w ∧ budget w ≤ 63 ∨
        67 ≤ budget w) →
      ∃ f : Fold w, Binary.decode w (p.answer w) = some f ∧ legal w f.pos ∧
        (69 * optimum w + 199) / 200 ≤ contacts w f.pos :=
  as_far_as Circle.Short.through37 (by decide)

end SquareFold
