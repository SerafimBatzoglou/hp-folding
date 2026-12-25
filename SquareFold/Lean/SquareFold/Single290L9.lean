module

public import SquareFold.Single290LLow

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem L9_16 : rowL 9 16 = true := by
  apply sliceL 9 16 28 <;> decide +kernel

private theorem L9_17 : rowL 9 17 = true := by
  apply sliceL 9 17 27 <;> decide +kernel

private theorem L9_18 : rowL 9 18 = true := by decide +kernel

private theorem L9_19 : rowL 9 19 = true := by decide +kernel

private theorem L9_20 : rowL 9 20 = true := by decide +kernel

private theorem L9_21 : rowL 9 21 = true := by decide +kernel

theorem L9 : Sparse.segment (singleCut 22) 30 30 31 43 9 9 := by
  exact splitL 9 L9_16 L9_17 L9_18 L9_19 L9_20 L9_21

end SquareFold.Middle.SingleScan
