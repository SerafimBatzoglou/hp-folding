module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q13

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_14_18 : row4 14 18 = true := by decide +kernel

private theorem r4_14_19 : row4 14 19 = true := by decide +kernel

private theorem r4_14_20 : row4 14 20 = true := by decide +kernel

private theorem r4_14_21 : row4 14 21 = true := by decide +kernel

private theorem r4_14_22 : row4 14 22 = true := by decide +kernel

private theorem r4_14_23 : row4 14 23 = true := by decide +kernel

private theorem r4_14_24 : row4 14 24 = true := by decide +kernel

theorem r4_14 : Sparse.segment (linked 26) 36 36 36 51 14 14 := by
  refine split4 14
    r4_14_18 r4_14_19 r4_14_20 r4_14_21 r4_14_22 r4_14_23 r4_14_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
