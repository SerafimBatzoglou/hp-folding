module

public import SquareFold.WideArc9Q13A

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q13_23_33 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 33 = true := by decide +kernel

private theorem q13_23_34 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 34 = true := by decide +kernel

private theorem q13_23_35 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 35 = true := by decide +kernel

private theorem q13_23_36 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 36 = true := by decide +kernel

private theorem q13_23_37 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 37 = true := by decide +kernel

private theorem q13_23_38 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 38 = true := by decide +kernel

private theorem q13_23_39 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 39 = true := by decide +kernel

private theorem q13_23_40 : Sparse.band (wideArcCut 31) 13 13 43 43 43 61 23 40 = true := by decide +kernel

theorem q13_23 : row 13 23 = true :=
  full23 13 q13_23_33 q13_23_34 q13_23_35 q13_23_36 q13_23_37 q13_23_38 q13_23_39 q13_23_40

end SquareFold.Middle.WideArcScan
