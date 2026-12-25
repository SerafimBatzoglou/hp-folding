module

public import HP3D.CompactScanData

/-! Check all 2,621 original transitions and the 1,005 required price updates. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

set_option maxRecDepth 20000
set_option maxHeartbeats 60000000

theorem mapped : covers state edge index := by decide +kernel

theorem checked : admissible ray prices edge steps := by decide +kernel

theorem support {p : ArcId → ℝ} (h : Flow p) {f : LinearCost} (ok : Good (rays ray) f) :
    0 ≤ f (bundle (col p)) :=
  aggregate h mapped checked ok

end Scan

end
end HP3D.Profile.Compact
