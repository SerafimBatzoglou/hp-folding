module

public import SquareFold.WideArc9Split

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem q5 : Sparse.segment (wideArcCut 31) 43 43 43 61 0 5 := by
  apply Sparse.one
  decide +kernel

theorem q6 : Sparse.segment (wideArcCut 31) 43 43 43 61 6 6 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.WideArcScan
