module

public import HP3D.CompactScanThroughD
public import HP3D.CompactFullEComplete

/-! Apply the larger-match comparison through 470/1000. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open Runs.Strip.Detour.Library

theorem after_acde (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Above (470/1000)) : ThreeQuarters := by
  apply after_acd s p w
  intro P f d u v q l
  rcases le_or_gt (col P 2) (470/1000) with h|h
  · exact FullE.complete f d q l.le h u.le v.le
  exact r P f d u v q h

end Scan
end
end HP3D.Profile.Compact
