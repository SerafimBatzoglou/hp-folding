module

public import HP3D.HistoryData

/-! Certify that every legal seven-label path is represented by a row in the candidate data. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

namespace Local
open Scan

namespace Batch

set_option maxRecDepth 2000 in
set_option maxHeartbeats 4000000 in
theorem checked : covers planes 7 0 allBits starts := by decide +kernel

theorem contains (e : History.Edge) : ∃ i, Encodes planes e i :=
  exists_row checked e

end Batch
end Local
end
end HP3D.Profile
