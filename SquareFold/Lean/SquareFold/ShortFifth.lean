module

public import SquareFold.ShortFourth
public import SquareFold.Batch23W17Tail012

/-! Seventeen contacts suffice through budget 49. -/
@[expose] public section
namespace SquareFold
open SquareHP

theorem Circle.Short.through49 : Circle.Short.Through 49 :=
  Circle.Short.extend Circle.Short.through46 Circle.Orbit.Batch23W17.covered
    (by decide) (by decide) (by decide) (by decide)

theorem Sweep.timed49_61 : Sweep.Within (fun w => budget w ≤ 49 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through49

end SquareFold
