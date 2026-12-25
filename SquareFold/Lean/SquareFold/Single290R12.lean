module

public import SquareFold.Single290R11

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem R12_15 : rowR 12 15 = true := by
  apply sliceR 12 15 28 <;> decide +kernel

private theorem R12_16 : rowR 12 16 = true := by
  apply sliceR 12 16 28 <;> decide +kernel

private theorem R12_17 : rowR 12 17 = true := by
  apply sliceR 12 17 27 <;> decide +kernel

private theorem R12_18 : rowR 12 18 = true := by decide +kernel

private theorem R12_19 : rowR 12 19 = true := by decide +kernel

private theorem R12_20 : rowR 12 20 = true := by decide +kernel

private theorem R12_21 : rowR 12 21 = true := by decide +kernel

theorem R12 : Sparse.segment (singleCut 22) 30 31 30 43 12 12 := by
  exact splitR 12 R12_15 R12_16 R12_17 R12_18 R12_19 R12_20 R12_21

end SquareFold.Middle.SingleScan
