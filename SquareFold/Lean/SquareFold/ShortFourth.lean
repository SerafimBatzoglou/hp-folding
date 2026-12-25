module

public import SquareFold.ShortThird
public import SquareFold.Batch21W16Tail028

/-! Sixteen contacts suffice through budget 46. -/
@[expose] public section
namespace SquareFold
open SquareHP

theorem Circle.Short.through46 : Circle.Short.Through 46 :=
  Circle.Short.extend Circle.Short.through43 Circle.Orbit.Batch21W16.covered
    (by decide) (by decide) (by decide) (by decide)

theorem Sweep.timed46_61 : Sweep.Within (fun w => budget w ≤ 46 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through46

end SquareFold
