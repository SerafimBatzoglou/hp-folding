module

public import SquareFold.WideArc9Q14C

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q14_26_34 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 34 = true := by decide +kernel

private theorem q14_26_35_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 35 = true := by decide +kernel
private theorem q14_26_35_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 35 = true := by decide +kernel
private theorem q14_26_35_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 35 = true := by decide +kernel
private theorem q14_26_35_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 35 = true := by decide +kernel
private theorem q14_26_35 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 35 = true :=
  Sparse.part_cover q14_26_35_0 q14_26_35_1 q14_26_35_2 q14_26_35_3

private theorem q14_26_36_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 36 = true := by decide +kernel
private theorem q14_26_36_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 36 = true := by decide +kernel
private theorem q14_26_36_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 36 = true := by decide +kernel
private theorem q14_26_36_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 36 = true := by decide +kernel
private theorem q14_26_36 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 36 = true :=
  Sparse.part_cover q14_26_36_0 q14_26_36_1 q14_26_36_2 q14_26_36_3

private theorem q14_26_37_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 37 = true := by decide +kernel
private theorem q14_26_37_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 37 = true := by decide +kernel
private theorem q14_26_37_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 37 = true := by decide +kernel
private theorem q14_26_37_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 37 = true := by decide +kernel
private theorem q14_26_37 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 37 = true :=
  Sparse.part_cover q14_26_37_0 q14_26_37_1 q14_26_37_2 q14_26_37_3

private theorem q14_26_38_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 38 = true := by decide +kernel
private theorem q14_26_38_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 38 = true := by decide +kernel
private theorem q14_26_38_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 38 = true := by decide +kernel
private theorem q14_26_38_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 38 = true := by decide +kernel
private theorem q14_26_38 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 38 = true :=
  Sparse.part_cover q14_26_38_0 q14_26_38_1 q14_26_38_2 q14_26_38_3

private theorem q14_26_39_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 39 = true := by decide +kernel
private theorem q14_26_39_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 39 = true := by decide +kernel
private theorem q14_26_39_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 39 = true := by decide +kernel
private theorem q14_26_39_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 39 = true := by decide +kernel
private theorem q14_26_39 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 39 = true :=
  Sparse.part_cover q14_26_39_0 q14_26_39_1 q14_26_39_2 q14_26_39_3

private theorem q14_26_40_0 : Sparse.partBand 0 (wideArcCut 31) 14 14 43 43 43 61 26 40 = true := by decide +kernel
private theorem q14_26_40_1 : Sparse.partBand 1 (wideArcCut 31) 14 14 43 43 43 61 26 40 = true := by decide +kernel
private theorem q14_26_40_2 : Sparse.partBand 2 (wideArcCut 31) 14 14 43 43 43 61 26 40 = true := by decide +kernel
private theorem q14_26_40_3 : Sparse.partBand 3 (wideArcCut 31) 14 14 43 43 43 61 26 40 = true := by decide +kernel
private theorem q14_26_40 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 40 = true :=
  Sparse.part_cover q14_26_40_0 q14_26_40_1 q14_26_40_2 q14_26_40_3

private theorem q14_26_41 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 41 = true := by decide +kernel

private theorem q14_26_42 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 26 42 = true := by decide +kernel

theorem q14_26 : row 14 26 = true :=
  full26 14 q14_26_34 q14_26_35 q14_26_36 q14_26_37 q14_26_38 q14_26_39 q14_26_40 q14_26_41 q14_26_42

private theorem q14_27_35 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 35 = true := by decide +kernel

private theorem q14_27_36 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 36 = true := by decide +kernel

private theorem q14_27_37 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 37 = true := by decide +kernel

private theorem q14_27_38 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 38 = true := by decide +kernel

private theorem q14_27_39 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 39 = true := by decide +kernel

private theorem q14_27_40 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 40 = true := by decide +kernel

private theorem q14_27_41 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 41 = true := by decide +kernel

private theorem q14_27_42 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 27 42 = true := by decide +kernel

theorem q14_27 : row 14 27 = true :=
  full27 14 q14_27_35 q14_27_36 q14_27_37 q14_27_38 q14_27_39 q14_27_40 q14_27_41 q14_27_42

private theorem q14_28_37 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 37 = true := by decide +kernel

private theorem q14_28_38 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 38 = true := by decide +kernel

private theorem q14_28_39 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 39 = true := by decide +kernel

private theorem q14_28_40 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 40 = true := by decide +kernel

private theorem q14_28_41 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 41 = true := by decide +kernel

private theorem q14_28_42 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 42 = true := by decide +kernel

private theorem q14_28_43 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 28 43 = true := by decide +kernel

theorem q14_28 : row 14 28 = true :=
  full28 14 q14_28_37 q14_28_38 q14_28_39 q14_28_40 q14_28_41 q14_28_42 q14_28_43

private theorem q14_29_41 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 29 41 = true := by decide +kernel

private theorem q14_29_42 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 29 42 = true := by decide +kernel

private theorem q14_29_43 : Sparse.band (wideArcCut 31) 14 14 43 43 43 61 29 43 = true := by decide +kernel

theorem q14_29 : row 14 29 = true :=
  full29 14 q14_29_41 q14_29_42 q14_29_43

private theorem q14_30 : row 14 30 = true := by decide +kernel

theorem q14 : Sparse.segment (wideArcCut 31) 43 43 43 61 14 14 := by
  exact splitRow 14 q14_22 q14_23 q14_24 q14_25 q14_26 q14_27 q14_28 q14_29 q14_30

end SquareFold.Middle.WideArcScan
