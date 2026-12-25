module

public import HP3D.CompactIntervalCAux

/-! Main coefficient test for interval C. -/
@[expose] public section
namespace HP3D.Profile.Compact.IntervalC
open HP3D.Wide.Tensor

set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

theorem checkedMain : squared 135 12 (purePart ++ mainFees) prices deductions squares := by decide +kernel

end HP3D.Profile.Compact.IntervalC
