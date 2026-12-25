module

public import SquareFold.DualCut7Low

@[expose] public section
namespace SquareFold.Middle.DualCutScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem band12 : Sparse.segment (dualCuts 29) 40 41 40 57 12 12 := by
  apply Sparse.one
  decide +kernel

theorem band13 : Sparse.segment (dualCuts 29) 40 41 40 57 13 13 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.DualCutScan
