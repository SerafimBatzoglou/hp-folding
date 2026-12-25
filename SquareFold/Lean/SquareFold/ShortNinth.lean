module

public import SquareFold.Algorithm
public import SquareFold.Batch28W21Tail296
public import SquareFold.Batch28W21BTail323
public import SquareFold.Batch28W21CTail250

/-! The three adjacent ranges give 21 contacts and close budgets 58–60. -/
@[expose] public section
namespace SquareFold.Circle

theorem Orbit.Batch28W21.covered : Orbit.AtScore 28 21 :=
  LastRanges.joined Orbit.Batch28W21.total296 Orbit.Batch28W21B.total323
    Orbit.Batch28W21C.total250

theorem Short.through60 : Short.Through 60 :=
  Short.extend Short.through57 Orbit.Batch28W21.covered
    (by decide) (by decide) (by decide) (by decide)

end SquareFold.Circle
