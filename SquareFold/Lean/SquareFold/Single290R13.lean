module

public import SquareFold.Single290R12

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R13_15 : rowR 13 15 = true := by
  apply sliceR 13 15 28 <;> decide +kernel

private theorem R13_16 : rowR 13 16 = true := by
  apply sliceR 13 16 28 <;> decide +kernel

private theorem R13_17 : rowR 13 17 = true := by
  apply sliceR 13 17 27 <;> decide +kernel

private theorem R13_18 : rowR 13 18 = true := by decide +kernel

private theorem R13_19 : rowR 13 19 = true := by decide +kernel

private theorem R13_20 : rowR 13 20 = true := by decide +kernel

private theorem R13_21 : rowR 13 21 = true := by decide +kernel

theorem R13 : Sparse.segment (singleCut 22) 30 31 30 43 13 13 := by
  exact splitR 13 R13_15 R13_16 R13_17 R13_18 R13_19 R13_20 R13_21

end SquareFold.Middle.SingleScan
