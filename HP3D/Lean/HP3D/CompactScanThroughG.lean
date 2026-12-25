module

public import HP3D.CompactScanThroughF
public import HP3D.CompactFullGComplete

/-! The complete comparison reduces the theorem to the two basic and six binary strip tests. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open Runs.Strip.Detour.Library

theorem after_acdefg (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) : ThreeQuarters := by
  apply after_acdef s p w
  intro P f d u v q l
  exact FullG.complete f d q l.le q.upper.le u.le v.le

end Scan
end
end HP3D.Profile.Compact
