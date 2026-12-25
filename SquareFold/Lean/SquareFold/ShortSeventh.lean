module

public import SquareFold.ShortSixth
public import SquareFold.Batch26W19Tail041

/-! Nineteen contacts suffice through budget 55. -/
@[expose] public section
namespace SquareFold
open SquareHP

theorem Circle.Short.through55 : Circle.Short.Through 55 :=
  Circle.Short.extend Circle.Short.through52 Circle.Orbit.Batch26W19.covered
    (by decide) (by decide) (by decide) (by decide)

theorem Sweep.timed55_61 : Sweep.Within (fun w => budget w ≤ 55 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through55

end SquareFold
