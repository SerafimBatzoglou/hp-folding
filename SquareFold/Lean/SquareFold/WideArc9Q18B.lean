module

public import SquareFold.WideArc9Q18A

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q18_23_33 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 33 = true := by decide +kernel

private theorem q18_23_34 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 34 = true := by decide +kernel

private theorem q18_23_35_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 35 = true := by decide +kernel
private theorem q18_23_35_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 35 = true := by decide +kernel
private theorem q18_23_35_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 35 = true := by decide +kernel
private theorem q18_23_35_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 35 = true := by decide +kernel
private theorem q18_23_35 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 35 = true :=
  Sparse.part_cover q18_23_35_0 q18_23_35_1 q18_23_35_2 q18_23_35_3

private theorem q18_23_36_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 36 = true := by decide +kernel
private theorem q18_23_36_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 36 = true := by decide +kernel
private theorem q18_23_36_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 36 = true := by decide +kernel
private theorem q18_23_36_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 36 = true := by decide +kernel
private theorem q18_23_36 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 36 = true :=
  Sparse.part_cover q18_23_36_0 q18_23_36_1 q18_23_36_2 q18_23_36_3

private theorem q18_23_37_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 37 = true := by decide +kernel
private theorem q18_23_37_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 37 = true := by decide +kernel
private theorem q18_23_37_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 37 = true := by decide +kernel
private theorem q18_23_37_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 37 = true := by decide +kernel
private theorem q18_23_37 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 37 = true :=
  Sparse.part_cover q18_23_37_0 q18_23_37_1 q18_23_37_2 q18_23_37_3

private theorem q18_23_38_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 38 = true := by decide +kernel
private theorem q18_23_38_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 38 = true := by decide +kernel
private theorem q18_23_38_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 38 = true := by decide +kernel
private theorem q18_23_38_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 38 = true := by decide +kernel
private theorem q18_23_38 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 38 = true :=
  Sparse.part_cover q18_23_38_0 q18_23_38_1 q18_23_38_2 q18_23_38_3

private theorem q18_23_39_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 39 = true := by decide +kernel
private theorem q18_23_39_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 39 = true := by decide +kernel
private theorem q18_23_39_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 39 = true := by decide +kernel
private theorem q18_23_39_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 39 = true := by decide +kernel
private theorem q18_23_39 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 39 = true :=
  Sparse.part_cover q18_23_39_0 q18_23_39_1 q18_23_39_2 q18_23_39_3

private theorem q18_23_40_0 : Sparse.partBand 0 (wideArcCut 31) 18 18 43 43 43 61 23 40 = true := by decide +kernel
private theorem q18_23_40_1 : Sparse.partBand 1 (wideArcCut 31) 18 18 43 43 43 61 23 40 = true := by decide +kernel
private theorem q18_23_40_2 : Sparse.partBand 2 (wideArcCut 31) 18 18 43 43 43 61 23 40 = true := by decide +kernel
private theorem q18_23_40_3 : Sparse.partBand 3 (wideArcCut 31) 18 18 43 43 43 61 23 40 = true := by decide +kernel
private theorem q18_23_40 : Sparse.band (wideArcCut 31) 18 18 43 43 43 61 23 40 = true :=
  Sparse.part_cover q18_23_40_0 q18_23_40_1 q18_23_40_2 q18_23_40_3

theorem q18_23 : row 18 23 = true :=
  full23 18 q18_23_33 q18_23_34 q18_23_35 q18_23_36 q18_23_37 q18_23_38 q18_23_39 q18_23_40

end SquareFold.Middle.WideArcScan
