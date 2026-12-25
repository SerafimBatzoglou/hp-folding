module

public import SquareFold.Single290RLow

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R9_15 : rowR 9 15 = true := by
  apply sliceR 9 15 28 <;> decide +kernel

private theorem R9_16 : rowR 9 16 = true := by
  apply sliceR 9 16 28 <;> decide +kernel

private theorem R9_17 : rowR 9 17 = true := by
  apply sliceR 9 17 27 <;> decide +kernel

private theorem R9_18 : rowR 9 18 = true := by decide +kernel

private theorem R9_19 : rowR 9 19 = true := by decide +kernel

private theorem R9_20 : rowR 9 20 = true := by decide +kernel

private theorem R9_21 : rowR 9 21 = true := by decide +kernel

theorem R9 : Sparse.segment (singleCut 22) 30 31 30 43 9 9 := by
  exact splitR 9 R9_15 R9_16 R9_17 R9_18 R9_19 R9_20 R9_21

end SquareFold.Middle.SingleScan
