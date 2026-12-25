module

public import SquareFold.LinkSplit
public import SquareFold.Link4Q10

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r4_11_18 : row4 11 18 = true := by decide +kernel

private theorem r4_11_19 : row4 11 19 = true := by decide +kernel

private theorem r4_11_20 : row4 11 20 = true := by decide +kernel

private theorem r4_11_21 : row4 11 21 = true := by decide +kernel

private theorem r4_11_22 : row4 11 22 = true := by decide +kernel

private theorem r4_11_23 : row4 11 23 = true := by decide +kernel

private theorem r4_11_24 : row4 11 24 = true := by decide +kernel

theorem r4_11 : Sparse.segment (linked 26) 36 36 36 51 11 11 := by
  refine split4 11
    r4_11_18 r4_11_19 r4_11_20 r4_11_21 r4_11_22 r4_11_23 r4_11_24 ?_
  decide +kernel

end SquareFold.Middle.LinkScan
