module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q9

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_10_18 : row4 10 18 = true := by decide +kernel

private theorem r4_10_19 : row4 10 19 = true := by decide +kernel

private theorem r4_10_20 : row4 10 20 = true := by decide +kernel

private theorem r4_10_21 : row4 10 21 = true := by decide +kernel

private theorem r4_10_22 : row4 10 22 = true := by decide +kernel

private theorem r4_10_23 : row4 10 23 = true := by decide +kernel

private theorem r4_10_24 : row4 10 24 = true := by decide +kernel

theorem r4_10 : Sparse.segment (linked 26) 36 36 36 51 10 10 := by
  refine split4 10
    r4_10_18 r4_10_19 r4_10_20 r4_10_21 r4_10_22 r4_10_23 r4_10_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
