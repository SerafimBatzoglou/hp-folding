module

public import SquareFold.SlotSplit
public import SquareFold.Slot19Q14

@[expose] public section
namespace SquareFold.Middle.SlotScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r29_0 : part 15 29 0 4 = true := by decide +kernel

private theorem r29_5 : part 15 29 5 6 = true := by decide +kernel

private theorem r29_7 : part 15 29 7 8 = true := by decide +kernel

private theorem r29_9 : part 15 29 9 0 = true := by decide +kernel

private theorem r30_0 : part 15 30 0 4 = true := by decide +kernel

private theorem r30_5 : part 15 30 5 6 = true := by decide +kernel

private theorem r30_7 : part 15 30 7 8 = true := by decide +kernel

private theorem r30_9 : part 15 30 9 0 = true := by decide +kernel

theorem band15 : Sparse.segment (slots 41) 57 58 57 81 15 15 := by
  apply SlotScan.split
  · exact per_row _ _ r29_0 r29_5 r29_7 r29_9
  · exact per_row _ _ r30_0 r30_5 r30_7 r30_9
  decide +kernel

end SquareFold.Middle.SlotScan
