module

public import SquareFold.SingleSplit

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R7 : Sparse.segment (singleCut 22) 30 31 30 43 0 7 := by
  apply Sparse.one
  decide +kernel

theorem R8 : Sparse.segment (singleCut 22) 30 31 30 43 8 8 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.SingleScan
