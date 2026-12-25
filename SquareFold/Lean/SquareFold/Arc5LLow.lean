module

public import SquareFold.Arc5Split

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L6 : Sparse.segment (arcCut 27) 37 37 38 53 0 6 := by
  apply Sparse.one
  decide +kernel

theorem L7 : Sparse.segment (arcCut 27) 37 37 38 53 7 7 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.ArcScan
