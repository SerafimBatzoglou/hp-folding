module

public import SquareFold.WideArc9Q17B

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q17_24_33 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 33 = true := by decide +kernel

private theorem q17_24_34 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 34 = true := by decide +kernel

private theorem q17_24_35_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 35 = true := by decide +kernel
private theorem q17_24_35_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 35 = true := by decide +kernel
private theorem q17_24_35_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 35 = true := by decide +kernel
private theorem q17_24_35_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 35 = true := by decide +kernel
private theorem q17_24_35 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 35 = true :=
  Sparse.part_cover q17_24_35_0 q17_24_35_1 q17_24_35_2 q17_24_35_3

private theorem q17_24_36_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 36 = true := by decide +kernel
private theorem q17_24_36_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 36 = true := by decide +kernel
private theorem q17_24_36_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 36 = true := by decide +kernel
private theorem q17_24_36_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 36 = true := by decide +kernel
private theorem q17_24_36 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 36 = true :=
  Sparse.part_cover q17_24_36_0 q17_24_36_1 q17_24_36_2 q17_24_36_3

private theorem q17_24_37_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 37 = true := by decide +kernel
private theorem q17_24_37_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 37 = true := by decide +kernel
private theorem q17_24_37_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 37 = true := by decide +kernel
private theorem q17_24_37_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 37 = true := by decide +kernel
private theorem q17_24_37 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 37 = true :=
  Sparse.part_cover q17_24_37_0 q17_24_37_1 q17_24_37_2 q17_24_37_3

private theorem q17_24_38_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 38 = true := by decide +kernel
private theorem q17_24_38_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 38 = true := by decide +kernel
private theorem q17_24_38_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 38 = true := by decide +kernel
private theorem q17_24_38_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 38 = true := by decide +kernel
private theorem q17_24_38 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 38 = true :=
  Sparse.part_cover q17_24_38_0 q17_24_38_1 q17_24_38_2 q17_24_38_3

private theorem q17_24_39_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 39 = true := by decide +kernel
private theorem q17_24_39_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 39 = true := by decide +kernel
private theorem q17_24_39_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 39 = true := by decide +kernel
private theorem q17_24_39_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 39 = true := by decide +kernel
private theorem q17_24_39 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 39 = true :=
  Sparse.part_cover q17_24_39_0 q17_24_39_1 q17_24_39_2 q17_24_39_3

private theorem q17_24_40_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 24 40 = true := by decide +kernel
private theorem q17_24_40_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 24 40 = true := by decide +kernel
private theorem q17_24_40_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 24 40 = true := by decide +kernel
private theorem q17_24_40_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 24 40 = true := by decide +kernel
private theorem q17_24_40 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 40 = true :=
  Sparse.part_cover q17_24_40_0 q17_24_40_1 q17_24_40_2 q17_24_40_3

private theorem q17_24_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 24 41 = true := by decide +kernel

theorem q17_24 : row 17 24 = true :=
  full24 17 q17_24_33 q17_24_34 q17_24_35 q17_24_36 q17_24_37 q17_24_38 q17_24_39 q17_24_40 q17_24_41

private theorem q17_25_34 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 34 = true := by decide +kernel

private theorem q17_25_35_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 35 = true := by decide +kernel
private theorem q17_25_35_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 35 = true := by decide +kernel
private theorem q17_25_35_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 35 = true := by decide +kernel
private theorem q17_25_35_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 35 = true := by decide +kernel
private theorem q17_25_35 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 35 = true :=
  Sparse.part_cover q17_25_35_0 q17_25_35_1 q17_25_35_2 q17_25_35_3

private theorem q17_25_36_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 36 = true := by decide +kernel
private theorem q17_25_36_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 36 = true := by decide +kernel
private theorem q17_25_36_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 36 = true := by decide +kernel
private theorem q17_25_36_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 36 = true := by decide +kernel
private theorem q17_25_36 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 36 = true :=
  Sparse.part_cover q17_25_36_0 q17_25_36_1 q17_25_36_2 q17_25_36_3

private theorem q17_25_37_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 37 = true := by decide +kernel
private theorem q17_25_37_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 37 = true := by decide +kernel
private theorem q17_25_37_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 37 = true := by decide +kernel
private theorem q17_25_37_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 37 = true := by decide +kernel
private theorem q17_25_37 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 37 = true :=
  Sparse.part_cover q17_25_37_0 q17_25_37_1 q17_25_37_2 q17_25_37_3

private theorem q17_25_38_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 38 = true := by decide +kernel
private theorem q17_25_38_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 38 = true := by decide +kernel
private theorem q17_25_38_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 38 = true := by decide +kernel
private theorem q17_25_38_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 38 = true := by decide +kernel
private theorem q17_25_38 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 38 = true :=
  Sparse.part_cover q17_25_38_0 q17_25_38_1 q17_25_38_2 q17_25_38_3

private theorem q17_25_39_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 39 = true := by decide +kernel
private theorem q17_25_39_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 39 = true := by decide +kernel
private theorem q17_25_39_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 39 = true := by decide +kernel
private theorem q17_25_39_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 39 = true := by decide +kernel
private theorem q17_25_39 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 39 = true :=
  Sparse.part_cover q17_25_39_0 q17_25_39_1 q17_25_39_2 q17_25_39_3

private theorem q17_25_40_0 : Sparse.partBand 0 (wideArcCut 31) 17 17 43 43 43 61 25 40 = true := by decide +kernel
private theorem q17_25_40_1 : Sparse.partBand 1 (wideArcCut 31) 17 17 43 43 43 61 25 40 = true := by decide +kernel
private theorem q17_25_40_2 : Sparse.partBand 2 (wideArcCut 31) 17 17 43 43 43 61 25 40 = true := by decide +kernel
private theorem q17_25_40_3 : Sparse.partBand 3 (wideArcCut 31) 17 17 43 43 43 61 25 40 = true := by decide +kernel
private theorem q17_25_40 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 40 = true :=
  Sparse.part_cover q17_25_40_0 q17_25_40_1 q17_25_40_2 q17_25_40_3

private theorem q17_25_41 : Sparse.band (wideArcCut 31) 17 17 43 43 43 61 25 41 = true := by decide +kernel

theorem q17_25 : row 17 25 = true :=
  full25 17 q17_25_34 q17_25_35 q17_25_36 q17_25_37 q17_25_38 q17_25_39 q17_25_40 q17_25_41

end SquareFold.Middle.WideArcScan
