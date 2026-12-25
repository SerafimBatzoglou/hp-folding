module

public import SquareFold.WideArc9Q12
public import SquareFold.WideArc9Cells

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q13_22_33 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 33 = true := by decide +kernel

private theorem q13_22_34 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 34 = true := by decide +kernel

private theorem q13_22_35 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 35 = true := by decide +kernel

private theorem q13_22_36 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 36 = true := by decide +kernel

private theorem q13_22_37 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 37 = true := by decide +kernel

private theorem q13_22_38 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 38 = true := by decide +kernel

private theorem q13_22_39 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 39 = true := by decide +kernel

private theorem q13_22_40 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 22 40 = true := by decide +kernel

theorem q13_22 : row 13 22 = true :=
  full22 13 q13_22_33 q13_22_34 q13_22_35 q13_22_36 q13_22_37 q13_22_38 q13_22_39 q13_22_40

end SquareFold.Middle.WideArcScan
