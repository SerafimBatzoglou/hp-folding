module

public import HP3D.CompactIntervalB

/-! Aux coefficient test for interval B. -/
@[expose] public section
namespace HP3D.Profile.Compact.IntervalB
open HP3D.Wide.Tensor

set_option maxHeartbeats 65000000
set_option maxRecDepth 18000

theorem checkedAux : Mixed.certify 135 12 17 (mixedPart ++ auxFees) := by decide +kernel

end HP3D.Profile.Compact.IntervalB
