module

public import SquareFold.WideArc9Q17C

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q17_26_34 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 34 = true := by decide +kernel

private theorem q17_26_35_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 35 = true := by decide +kernel
private theorem q17_26_35_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 35 = true := by decide +kernel
private theorem q17_26_35_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 35 = true := by decide +kernel
private theorem q17_26_35_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 35 = true := by decide +kernel
private theorem q17_26_35 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 35 = true :=
  Sparse.part_cover q17_26_35_0 q17_26_35_1 q17_26_35_2 q17_26_35_3

private theorem q17_26_36_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 36 = true := by decide +kernel
private theorem q17_26_36_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 36 = true := by decide +kernel
private theorem q17_26_36_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 36 = true := by decide +kernel
private theorem q17_26_36_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 36 = true := by decide +kernel
private theorem q17_26_36 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 36 = true :=
  Sparse.part_cover q17_26_36_0 q17_26_36_1 q17_26_36_2 q17_26_36_3

private theorem q17_26_37_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 37 = true := by decide +kernel
private theorem q17_26_37_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 37 = true := by decide +kernel
private theorem q17_26_37_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 37 = true := by decide +kernel
private theorem q17_26_37_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 37 = true := by decide +kernel
private theorem q17_26_37 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 37 = true :=
  Sparse.part_cover q17_26_37_0 q17_26_37_1 q17_26_37_2 q17_26_37_3

private theorem q17_26_38_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 38 = true := by decide +kernel
private theorem q17_26_38_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 38 = true := by decide +kernel
private theorem q17_26_38_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 38 = true := by decide +kernel
private theorem q17_26_38_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 38 = true := by decide +kernel
private theorem q17_26_38 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 38 = true :=
  Sparse.part_cover q17_26_38_0 q17_26_38_1 q17_26_38_2 q17_26_38_3

private theorem q17_26_39_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 39 = true := by decide +kernel
private theorem q17_26_39_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 39 = true := by decide +kernel
private theorem q17_26_39_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 39 = true := by decide +kernel
private theorem q17_26_39_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 39 = true := by decide +kernel
private theorem q17_26_39 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 39 = true :=
  Sparse.part_cover q17_26_39_0 q17_26_39_1 q17_26_39_2 q17_26_39_3

private theorem q17_26_40_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 26 40 = true := by decide +kernel
private theorem q17_26_40_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 26 40 = true := by decide +kernel
private theorem q17_26_40_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 26 40 = true := by decide +kernel
private theorem q17_26_40_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 26 40 = true := by decide +kernel
private theorem q17_26_40 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 40 = true :=
  Sparse.part_cover q17_26_40_0 q17_26_40_1 q17_26_40_2 q17_26_40_3

private theorem q17_26_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 41 = true := by decide +kernel

private theorem q17_26_42 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 26 42 = true := by decide +kernel

theorem q17_26 : row 17 26 = true :=
  full26 17 q17_26_34 q17_26_35 q17_26_36 q17_26_37 q17_26_38 q17_26_39 q17_26_40 q17_26_41 q17_26_42

private theorem q17_27_35 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 35 = true := by decide +kernel

private theorem q17_27_36 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 36 = true := by decide +kernel

private theorem q17_27_37 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 37 = true := by decide +kernel

private theorem q17_27_38 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 38 = true := by decide +kernel

private theorem q17_27_39 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 39 = true := by decide +kernel

private theorem q17_27_40 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 40 = true := by decide +kernel

private theorem q17_27_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 41 = true := by decide +kernel

private theorem q17_27_42 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 27 42 = true := by decide +kernel

theorem q17_27 : row 17 27 = true :=
  full27 17 q17_27_35 q17_27_36 q17_27_37 q17_27_38 q17_27_39 q17_27_40 q17_27_41 q17_27_42

private theorem q17_28_37 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 37 = true := by decide +kernel

private theorem q17_28_38 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 38 = true := by decide +kernel

private theorem q17_28_39 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 39 = true := by decide +kernel

private theorem q17_28_40 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 40 = true := by decide +kernel

private theorem q17_28_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 41 = true := by decide +kernel

private theorem q17_28_42 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 42 = true := by decide +kernel

private theorem q17_28_43 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 28 43 = true := by decide +kernel

theorem q17_28 : row 17 28 = true :=
  full28 17 q17_28_37 q17_28_38 q17_28_39 q17_28_40 q17_28_41 q17_28_42 q17_28_43

private theorem q17_29_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 29 41 = true := by decide +kernel

private theorem q17_29_42 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 29 42 = true := by decide +kernel

private theorem q17_29_43 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 29 43 = true := by decide +kernel

theorem q17_29 : row 17 29 = true :=
  full29 17 q17_29_41 q17_29_42 q17_29_43

private theorem q17_30 : row 17 30 = true := by decide +kernel

theorem q17 : Sparse.segment (wideArcCut 31) 43 43 43 61 17 17 := by
  exact splitRow 17 q17_22 q17_23 q17_24 q17_25 q17_26 q17_27 q17_28 q17_29 q17_30

end SquareFold.Middle.WideArcScan
