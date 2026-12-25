module

public import HP3D.CompactScanThroughE
public import HP3D.CompactFullFComplete

/-! Apply the larger-match comparison through 550/1000. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open Runs.Strip.Detour.Library

theorem after_acdef (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Above (550/1000)) : ThreeQuarters := by
  apply after_acde s p w
  intro P f d u v q l
  rcases le_or_gt (col P 2) (550/1000) with h|h
  · exact FullF.complete f d q l.le h u.le v.le
  exact r P f d u v q h

end Scan
end
end HP3D.Profile.Compact
