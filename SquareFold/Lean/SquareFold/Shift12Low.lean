module

public import SquareFold.ShiftScan

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r12_7 : Sparse.segment (offsetCuts 34) 47 48 47 67 0 7 := by
  apply Sparse.one
  decide +kernel

theorem r12_8 : Sparse.segment (offsetCuts 34) 47 48 47 67 8 8 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.ShiftScan
