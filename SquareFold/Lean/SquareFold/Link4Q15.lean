module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q14

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_15_18 : row4 15 18 = true := by decide +kernel

private theorem r4_15_19 : row4 15 19 = true := by decide +kernel

private theorem r4_15_20 : row4 15 20 = true := by decide +kernel

private theorem r4_15_21 : row4 15 21 = true := by decide +kernel

private theorem r4_15_22 : row4 15 22 = true := by decide +kernel

private theorem r4_15_23 : row4 15 23 = true := by decide +kernel

private theorem r4_15_24 : row4 15 24 = true := by decide +kernel

theorem r4_15 : Sparse.segment (linked 26) 36 36 36 51 15 15 := by
  refine split4 15
    r4_15_18 r4_15_19 r4_15_20 r4_15_21 r4_15_22 r4_15_23 r4_15_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
