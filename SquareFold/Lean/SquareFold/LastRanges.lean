module

public import SquareFold.ShortSeventh
public import SquareFold.PublicStatement
public import SquareFold.LaneKey

/-! The remaining interval calculations have exactly four inputs.
The fixed cuts come from nodes of the binary search tree. -/
@[expose] public section
namespace SquareFold.LastRanges
open Lane Circle

def cutOne : ℕ := 26 * 2^46
def cutTwo : ℕ := 55 * 2^46

theorem twenty (h : Range 27 20 0 (2^54)) : Short.Through 57 :=
  Short.extend Short.through55 (Range.enough h)
    (by decide) (by decide) (by decide) (by decide)

theorem joined (a : Range 28 21 0 cutOne) (b : Range 28 21 cutOne cutTwo)
    (c : Range 28 21 cutTwo (2^56)) : Orbit.AtScore 28 21 :=
  Range.enough (Range.join cutOne a (Range.join cutTwo b c))

theorem twentyOne (prior : Short.Through 57) (a : Range 28 21 0 cutOne)
    (b : Range 28 21 cutOne cutTwo) (c : Range 28 21 cutTwo (2^56)) :
    Short.Through 60 :=
  Short.extend prior (joined a b c)
    (by decide) (by decide) (by decide) (by decide)

theorem assemble (h : Range 27 20 0 (2^54)) (a : Range 28 21 0 cutOne)
    (b : Range 28 21 cutOne cutTwo) (c : Range 28 21 cutTwo (2^56)) :
    Certified :=
  Sweep.from_short (twentyOne (twenty h) a b c)

theorem statement (h : Range 27 20 0 (2^54)) (a : Range 28 21 0 cutOne)
    (b : Range 28 21 cutOne cutTwo) (c : Range 28 21 cutTwo (2^56)) :
    Public.Theorem :=
  Public.statement (assemble h a b c)

end SquareFold.LastRanges
