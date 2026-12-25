module

public import SquareFold.WideArc9Q14
public import SquareFold.WideArc9Cells

public import SquareFold.SparsePieces

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem q15_22_33 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 33 = true := by decide +kernel

private theorem q15_22_34 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 34 = true := by decide +kernel

private theorem q15_22_35_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 35 = true := by decide +kernel
private theorem q15_22_35_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 35 = true := by decide +kernel
private theorem q15_22_35_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 35 = true := by decide +kernel
private theorem q15_22_35_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 35 = true := by decide +kernel
private theorem q15_22_35 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 35 = true :=
  Sparse.part_cover q15_22_35_0 q15_22_35_1 q15_22_35_2 q15_22_35_3

private theorem q15_22_36_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 36 = true := by decide +kernel
private theorem q15_22_36_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 36 = true := by decide +kernel
private theorem q15_22_36_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 36 = true := by decide +kernel
private theorem q15_22_36_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 36 = true := by decide +kernel
private theorem q15_22_36 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 36 = true :=
  Sparse.part_cover q15_22_36_0 q15_22_36_1 q15_22_36_2 q15_22_36_3

private theorem q15_22_37_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 37 = true := by decide +kernel
private theorem q15_22_37_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 37 = true := by decide +kernel
private theorem q15_22_37_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 37 = true := by decide +kernel
private theorem q15_22_37_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 37 = true := by decide +kernel
private theorem q15_22_37 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 37 = true :=
  Sparse.part_cover q15_22_37_0 q15_22_37_1 q15_22_37_2 q15_22_37_3

private theorem q15_22_38_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 38 = true := by decide +kernel
private theorem q15_22_38_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 38 = true := by decide +kernel
private theorem q15_22_38_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 38 = true := by decide +kernel
private theorem q15_22_38_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 38 = true := by decide +kernel
private theorem q15_22_38 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 38 = true :=
  Sparse.part_cover q15_22_38_0 q15_22_38_1 q15_22_38_2 q15_22_38_3

private theorem q15_22_39_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 39 = true := by decide +kernel
private theorem q15_22_39_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 39 = true := by decide +kernel
private theorem q15_22_39_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 39 = true := by decide +kernel
private theorem q15_22_39_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 39 = true := by decide +kernel
private theorem q15_22_39 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 39 = true :=
  Sparse.part_cover q15_22_39_0 q15_22_39_1 q15_22_39_2 q15_22_39_3

private theorem q15_22_40_0 : Sparse.partBand 0 (wideArcCut 31) 15 15 43 43 43 61 22 40 = true := by decide +kernel
private theorem q15_22_40_1 : Sparse.partBand 1 (wideArcCut 31) 15 15 43 43 43 61 22 40 = true := by decide +kernel
private theorem q15_22_40_2 : Sparse.partBand 2 (wideArcCut 31) 15 15 43 43 43 61 22 40 = true := by decide +kernel
private theorem q15_22_40_3 : Sparse.partBand 3 (wideArcCut 31) 15 15 43 43 43 61 22 40 = true := by decide +kernel
private theorem q15_22_40 : Sparse.band (wideArcCut 31) 15 15 43 43 43 61 22 40 = true :=
  Sparse.part_cover q15_22_40_0 q15_22_40_1 q15_22_40_2 q15_22_40_3

theorem q15_22 : row 15 22 = true :=
  full22 15 q15_22_33 q15_22_34 q15_22_35 q15_22_36 q15_22_37 q15_22_38 q15_22_39 q15_22_40

end SquareFold.Middle.WideArcScan
