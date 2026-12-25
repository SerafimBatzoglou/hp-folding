module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q11

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_12_18 : row4 12 18 = true := by decide +kernel

private theorem r4_12_19 : row4 12 19 = true := by decide +kernel

private theorem r4_12_20 : row4 12 20 = true := by decide +kernel

private theorem r4_12_21 : row4 12 21 = true := by decide +kernel

private theorem r4_12_22 : row4 12 22 = true := by decide +kernel

private theorem r4_12_23 : row4 12 23 = true := by decide +kernel

private theorem r4_12_24 : row4 12 24 = true := by decide +kernel

theorem r4_12 : Sparse.segment (linked 26) 36 36 36 51 12 12 := by
  refine split4 12
    r4_12_18 r4_12_19 r4_12_20 r4_12_21 r4_12_22 r4_12_23 r4_12_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
