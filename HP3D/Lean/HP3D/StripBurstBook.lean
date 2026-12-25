module

public import HP3D.StripBurstBundle
public import HP3D.StripBurstRows0
public import HP3D.StripBurstLinks0_0
public import HP3D.StripBurstLinks0_1
public import HP3D.StripBurstLinks0_2
public import HP3D.StripBurstLinks0_3
public import HP3D.StripBurstLinks0_4
public import HP3D.StripBurstLinks0_5
public import HP3D.StripBurstLinks0_6
public import HP3D.StripBurstRows1
public import HP3D.StripBurstLinks1_0
public import HP3D.StripBurstLinks1_1
public import HP3D.StripBurstLinks1_2
public import HP3D.StripBurstLinks1_3
public import HP3D.StripBurstLinks1_4
public import HP3D.StripBurstLinks1_5
public import HP3D.StripBurstLinks1_6

/-! All 350 oriented shapes and 61,250 oriented pairs in the ordinary-row table. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Data

def side (p : Bool) : List Shape := if p then side1 else side0

theorem book : Book side := by
  constructor
  · intro p; cases p
    · exact length0
    exact length1
  · intro p; cases p
    · exact shapes0
    exact shapes1
  intro p; cases p
  · exact joined.by25 length0 joins0_0 joins0_1 joins0_2 joins0_3 joins0_4 joins0_5 joins0_6
  exact joined.by25 length1 joins1_0 joins1_1 joins1_2 joins1_3 joins1_4 joins1_5 joins1_6

end Burst.Data

end Detour.Library
end HP3D.Profile.Runs.Strip
