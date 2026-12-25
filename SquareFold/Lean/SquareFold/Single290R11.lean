module

public import SquareFold.Single290R10

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R11_15 : rowR 11 15 = true := by
  apply sliceR 11 15 28 <;> decide +kernel

private theorem R11_16 : rowR 11 16 = true := by
  apply sliceR 11 16 28 <;> decide +kernel

private theorem R11_17 : rowR 11 17 = true := by
  apply sliceR 11 17 27 <;> decide +kernel

private theorem R11_18 : rowR 11 18 = true := by decide +kernel

private theorem R11_19 : rowR 11 19 = true := by decide +kernel

private theorem R11_20 : rowR 11 20 = true := by decide +kernel

private theorem R11_21 : rowR 11 21 = true := by decide +kernel

theorem R11 : Sparse.segment (singleCut 22) 30 31 30 43 11 11 := by
  exact splitR 11 R11_15 R11_16 R11_17 R11_18 R11_19 R11_20 R11_21

end SquareFold.Middle.SingleScan
