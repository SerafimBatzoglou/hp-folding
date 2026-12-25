module

public import SquareFold.LinkSplit
public import SquareFold.Link4Low

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_9_18 : row4 9 18 = true := by decide +kernel

private theorem r4_9_19 : row4 9 19 = true := by decide +kernel

private theorem r4_9_20 : row4 9 20 = true := by decide +kernel

private theorem r4_9_21 : row4 9 21 = true := by decide +kernel

private theorem r4_9_22 : row4 9 22 = true := by decide +kernel

private theorem r4_9_23 : row4 9 23 = true := by decide +kernel

private theorem r4_9_24 : row4 9 24 = true := by decide +kernel

theorem r4_9 : Sparse.segment (linked 26) 36 36 36 51 9 9 := by
  refine split4 9
    r4_9_18 r4_9_19 r4_9_20 r4_9_21 r4_9_22 r4_9_23 r4_9_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
