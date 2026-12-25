module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q12

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_13_18 : row4 13 18 = true := by decide +kernel

private theorem r4_13_19 : row4 13 19 = true := by decide +kernel

private theorem r4_13_20 : row4 13 20 = true := by decide +kernel

private theorem r4_13_21 : row4 13 21 = true := by decide +kernel

private theorem r4_13_22 : row4 13 22 = true := by decide +kernel

private theorem r4_13_23 : row4 13 23 = true := by decide +kernel

private theorem r4_13_24 : row4 13 24 = true := by decide +kernel

theorem r4_13 : Sparse.segment (linked 26) 36 36 36 51 13 13 := by
  refine split4 13
    r4_13_18 r4_13_19 r4_13_20 r4_13_21 r4_13_22 r4_13_23 r4_13_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
