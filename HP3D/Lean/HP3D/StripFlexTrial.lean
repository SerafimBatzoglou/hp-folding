module

public import HP3D.StripFlexFork
public import HP3D.StripBurstTariff

/-! Boundary tests using the bare row, an independent waiting charge, and each of the two unequal-price windows. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Test

def raw (z : Bool) : Lane.Frame := ⟨true,true,z,true,⟨2,0⟩⟩
def deposit := offer false 0 2 (Data.sheet0.get true) 0 0
def child (z y : Bool) (v w : ℤ) : Lane.Node :=
  ⟨⟨true,z,true,y,⟨3,1⟩⟩,Lane.stack (Lane.point 0 true 0 v) (Lane.point 3 true 174 w)⟩

def run (q : Plan) (z : Bool) (v w : ℤ) :=
  fork q (raw z) deposit (child z false v 100) (child z true w 100)

def exactAt (q : Plan) (z : Bool) (v w : ℤ) (r : ℕ) :=
  match run q z v w with
  | none => false
  | some i =>
    decide (digit 20 i.value (Lane.slot 2 true 174) = 786432-2400+r ∧
      digit 20 i.value (Lane.slot 2 false 0) = 786432-2400) &&
    (run q z (v+1) w).isNone && (run q z v (w+1)).isNone

theorem boundary :
    exactAt .six false 1158 1083 617 = true ∧
    exactAt .nineteen true 1292 1125 575 = true ∧
    exactAt .plain true 1155 1155 545 = true := by decide +kernel

theorem corrupt :
    (fork .six (raw false) deposit (child true false 100 0) (child false true 100 0)).isNone
      = true ∧
    (aligned 0 0 (fill 20 9800 1048575) 0).isNone = true ∧
    (aligned 0 1 0 (fill 20 9800 1048575)).isNone = true := by decide +kernel

end Test

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
