module

public import SquareFold.DualCut7Left

@[expose] public section
namespace SquareFold.Middle.DualCutScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem band8 : Sparse.segment (dualCuts 29) 40 41 40 57 0 8 := by
  apply Sparse.one
  decide +kernel

theorem band9 : Sparse.segment (dualCuts 29) 40 41 40 57 9 9 := by
  apply Sparse.one
  decide +kernel

theorem band10 : Sparse.segment (dualCuts 29) 40 41 40 57 10 10 := by
  apply Sparse.one
  decide +kernel

theorem band11 : Sparse.segment (dualCuts 29) 40 41 40 57 11 11 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.DualCutScan
