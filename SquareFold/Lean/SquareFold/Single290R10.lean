module

public import SquareFold.Single290R9

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R10_15 : rowR 10 15 = true := by
  apply sliceR 10 15 28 <;> decide +kernel

private theorem R10_16 : rowR 10 16 = true := by
  apply sliceR 10 16 28 <;> decide +kernel

private theorem R10_17 : rowR 10 17 = true := by
  apply sliceR 10 17 27 <;> decide +kernel

private theorem R10_18 : rowR 10 18 = true := by decide +kernel

private theorem R10_19 : rowR 10 19 = true := by decide +kernel

private theorem R10_20 : rowR 10 20 = true := by decide +kernel

private theorem R10_21 : rowR 10 21 = true := by decide +kernel

theorem R10 : Sparse.segment (singleCut 22) 30 31 30 43 10 10 := by
  exact splitR 10 R10_15 R10_16 R10_17 R10_18 R10_19 R10_20 R10_21

end SquareFold.Middle.SingleScan
