module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q15

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_16_18 : row4 16 18 = true := by decide +kernel

private theorem r4_16_19 : row4 16 19 = true := by decide +kernel

private theorem r4_16_20 : row4 16 20 = true := by decide +kernel

private theorem r4_16_21 : row4 16 21 = true := by decide +kernel

private theorem r4_16_22 : row4 16 22 = true := by decide +kernel

private theorem r4_16_23 : row4 16 23 = true := by decide +kernel

private theorem r4_16_24 : row4 16 24 = true := by decide +kernel

theorem r4_16 : Sparse.segment (linked 26) 36 36 36 51 16 16 := by
  refine split4 16
    r4_16_18 r4_16_19 r4_16_20 r4_16_21 r4_16_22 r4_16_23 r4_16_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
