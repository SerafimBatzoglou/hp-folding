module

public import SquareFold.CutSixtyOne
public import SquareFold.Batch18W14Tail020
public import SquareFold.Batch20W15Tail000

/-! The thresholds for budgets 38 through 43. -/
@[expose] public section
namespace SquareFold
open SquareHP

namespace Circle.Short

theorem through40 : Through 40 :=
  extend through37 Orbit.Batch18W14.covered (by decide) (by decide) (by decide) (by decide)

theorem through43 : Through 43 :=
  extend through40 Orbit.Batch20W15.covered (by decide) (by decide) (by decide) (by decide)

end Circle.Short

theorem Sweep.timed43_61 : Sweep.Within (fun w => budget w ≤ 43 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through43

end SquareFold
