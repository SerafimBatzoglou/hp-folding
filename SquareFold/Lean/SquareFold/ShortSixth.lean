module

public import SquareFold.ShortFifth
public import SquareFold.Batch24W18Tail121

/-! Eighteen contacts suffice through budget 52. -/
@[expose] public section
namespace SquareFold
open SquareHP

theorem Circle.Short.through52 : Circle.Short.Through 52 :=
  Circle.Short.extend Circle.Short.through49 Circle.Orbit.Batch24W18.covered
    (by decide) (by decide) (by decide) (by decide)

theorem Sweep.timed52_61 : Sweep.Within (fun w => budget w ≤ 52 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through52

end SquareFold
