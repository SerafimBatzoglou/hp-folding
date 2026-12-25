module

public import SquareFold.LastRanges
public import SquareFold.Batch27W20Tail227

/-! Twenty contacts suffice through budget 57. -/
@[expose] public section
namespace SquareFold
open SquareHP Lane

theorem Circle.Short.through57 : Circle.Short.Through 57 :=
  LastRanges.twenty Circle.Orbit.Batch27W20.total227

theorem Sweep.timed57_61 : Sweep.Within (fun w => budget w ≤ 57 ∨ 61 ≤ budget w) :=
  Sweep.timed_short Circle.Short.through57

theorem Sweep.from_three (a : Range 28 21 0 LastRanges.cutOne)
    (b : Range 28 21 LastRanges.cutOne LastRanges.cutTwo)
    (c : Range 28 21 LastRanges.cutTwo (2^56)) : Certified :=
  Sweep.from_short (LastRanges.twentyOne Circle.Short.through57 a b c)

end SquareFold
