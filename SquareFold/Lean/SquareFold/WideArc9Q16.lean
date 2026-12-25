module

public import SquareFold.WideArc9Q16C

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q16_26_34 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 34 = true := by decide +kernel

private theorem q16_26_35_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 35 = true := by decide +kernel
private theorem q16_26_35_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 35 = true := by decide +kernel
private theorem q16_26_35_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 35 = true := by decide +kernel
private theorem q16_26_35_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 35 = true := by decide +kernel
private theorem q16_26_35 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 35 = true :=
  Sparse.part_cover q16_26_35_0 q16_26_35_1 q16_26_35_2 q16_26_35_3

private theorem q16_26_36_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 36 = true := by decide +kernel
private theorem q16_26_36_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 36 = true := by decide +kernel
private theorem q16_26_36_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 36 = true := by decide +kernel
private theorem q16_26_36_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 36 = true := by decide +kernel
private theorem q16_26_36 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 36 = true :=
  Sparse.part_cover q16_26_36_0 q16_26_36_1 q16_26_36_2 q16_26_36_3

private theorem q16_26_37_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 37 = true := by decide +kernel
private theorem q16_26_37_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 37 = true := by decide +kernel
private theorem q16_26_37_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 37 = true := by decide +kernel
private theorem q16_26_37_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 37 = true := by decide +kernel
private theorem q16_26_37 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 37 = true :=
  Sparse.part_cover q16_26_37_0 q16_26_37_1 q16_26_37_2 q16_26_37_3

private theorem q16_26_38_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 38 = true := by decide +kernel
private theorem q16_26_38_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 38 = true := by decide +kernel
private theorem q16_26_38_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 38 = true := by decide +kernel
private theorem q16_26_38_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 38 = true := by decide +kernel
private theorem q16_26_38 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 38 = true :=
  Sparse.part_cover q16_26_38_0 q16_26_38_1 q16_26_38_2 q16_26_38_3

private theorem q16_26_39_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 39 = true := by decide +kernel
private theorem q16_26_39_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 39 = true := by decide +kernel
private theorem q16_26_39_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 39 = true := by decide +kernel
private theorem q16_26_39_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 39 = true := by decide +kernel
private theorem q16_26_39 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 39 = true :=
  Sparse.part_cover q16_26_39_0 q16_26_39_1 q16_26_39_2 q16_26_39_3

private theorem q16_26_40_0 : Sparse.partBand 0 (wideArcCut 31) 16 16 43 43 43 61 26 40 = true := by decide +kernel
private theorem q16_26_40_1 : Sparse.partBand 1 (wideArcCut 31) 16 16 43 43 43 61 26 40 = true := by decide +kernel
private theorem q16_26_40_2 : Sparse.partBand 2 (wideArcCut 31) 16 16 43 43 43 61 26 40 = true := by decide +kernel
private theorem q16_26_40_3 : Sparse.partBand 3 (wideArcCut 31) 16 16 43 43 43 61 26 40 = true := by decide +kernel
private theorem q16_26_40 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 40 = true :=
  Sparse.part_cover q16_26_40_0 q16_26_40_1 q16_26_40_2 q16_26_40_3

private theorem q16_26_41 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 41 = true := by decide +kernel

private theorem q16_26_42 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 26 42 = true := by decide +kernel

theorem q16_26 : row 16 26 = true :=
  full26 16 q16_26_34 q16_26_35 q16_26_36 q16_26_37 q16_26_38 q16_26_39 q16_26_40 q16_26_41 q16_26_42

private theorem q16_27_35 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 35 = true := by decide +kernel

private theorem q16_27_36 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 36 = true := by decide +kernel

private theorem q16_27_37 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 37 = true := by decide +kernel

private theorem q16_27_38 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 38 = true := by decide +kernel

private theorem q16_27_39 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 39 = true := by decide +kernel

private theorem q16_27_40 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 40 = true := by decide +kernel

private theorem q16_27_41 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 41 = true := by decide +kernel

private theorem q16_27_42 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 27 42 = true := by decide +kernel

theorem q16_27 : row 16 27 = true :=
  full27 16 q16_27_35 q16_27_36 q16_27_37 q16_27_38 q16_27_39 q16_27_40 q16_27_41 q16_27_42

private theorem q16_28_37 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 37 = true := by decide +kernel

private theorem q16_28_38 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 38 = true := by decide +kernel

private theorem q16_28_39 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 39 = true := by decide +kernel

private theorem q16_28_40 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 40 = true := by decide +kernel

private theorem q16_28_41 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 41 = true := by decide +kernel

private theorem q16_28_42 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 42 = true := by decide +kernel

private theorem q16_28_43 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 28 43 = true := by decide +kernel

theorem q16_28 : row 16 28 = true :=
  full28 16 q16_28_37 q16_28_38 q16_28_39 q16_28_40 q16_28_41 q16_28_42 q16_28_43

private theorem q16_29_41 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 29 41 = true := by decide +kernel

private theorem q16_29_42 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 29 42 = true := by decide +kernel

private theorem q16_29_43 : Sparse.band (wideArcCut 31) 16 16 43 43 43 61 29 43 = true := by decide +kernel

theorem q16_29 : row 16 29 = true :=
  full29 16 q16_29_41 q16_29_42 q16_29_43

private theorem q16_30 : row 16 30 = true := by decide +kernel

theorem q16 : Sparse.segment (wideArcCut 31) 43 43 43 61 16 16 := by
  exact splitRow 16 q16_22 q16_23 q16_24 q16_25 q16_26 q16_27 q16_28 q16_29 q16_30

end SquareFold.Middle.WideArcScan
