module

public import SquareFold.DualCutScan

@[expose] public section
namespace SquareFold.Middle.DualCutScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem left8 : Sparse.segment (dualCuts 29) 40 40 41 57 0 8 := by
  apply Sparse.one
  decide +kernel

private theorem left9 : Sparse.segment (dualCuts 29) 40 40 41 57 9 9 := by
  apply Sparse.one
  decide +kernel

private theorem left10 : Sparse.segment (dualCuts 29) 40 40 41 57 10 10 := by
  apply Sparse.one
  decide +kernel

private theorem left11 : Sparse.segment (dualCuts 29) 40 40 41 57 11 11 := by
  apply Sparse.one
  decide +kernel

private theorem left12 : Sparse.segment (dualCuts 29) 40 40 41 57 12 12 := by
  apply Sparse.one
  decide +kernel

private theorem left13 : Sparse.segment (dualCuts 29) 40 40 41 57 13 13 := by
  apply Sparse.one
  decide +kernel

private theorem left14 : Sparse.segment (dualCuts 29) 40 40 41 57 14 14 := by
  apply Sparse.one
  decide +kernel

private theorem left15 : Sparse.segment (dualCuts 29) 40 40 41 57 15 15 := by
  apply Sparse.one
  decide +kernel

private theorem left16 : Sparse.segment (dualCuts 29) 40 40 41 57 16 16 := by
  apply Sparse.one
  decide +kernel

private theorem left18 : Sparse.segment (dualCuts 29) 40 40 41 57 17 18 := by
  apply Sparse.one
  decide +kernel

private theorem left19 : Sparse.segment (dualCuts 29) 40 40 41 57 19 19 := by
  apply Sparse.one
  decide +kernel

private theorem left20 : Sparse.segment (dualCuts 29) 40 40 41 57 20 20 := by
  apply Sparse.one
  decide +kernel

private theorem left21 : Sparse.segment (dualCuts 29) 40 40 41 57 21 21 := by
  apply Sparse.one
  decide +kernel

private theorem left22 : Sparse.segment (dualCuts 29) 40 40 41 57 22 22 := by
  apply Sparse.one
  decide +kernel

private theorem left23 : Sparse.segment (dualCuts 29) 40 40 41 57 23 23 := by
  apply Sparse.one
  decide +kernel

private theorem left24 : Sparse.segment (dualCuts 29) 40 40 41 57 24 24 := by
  apply Sparse.one
  decide +kernel

private theorem left25 : Sparse.segment (dualCuts 29) 40 40 41 57 25 25 := by
  apply Sparse.one
  decide +kernel

private theorem left26 : Sparse.segment (dualCuts 29) 40 40 41 57 26 26 := by
  apply Sparse.one
  decide +kernel

private theorem left27 : Sparse.segment (dualCuts 29) 40 40 41 57 27 27 := by
  apply Sparse.one
  decide +kernel

private theorem left28 : Sparse.segment (dualCuts 29) 40 40 41 57 28 28 := by
  apply Sparse.one
  decide +kernel

private theorem left30 : Sparse.segment (dualCuts 29) 40 40 41 57 29 30 := by
  apply Sparse.one
  decide +kernel

private theorem left64 : Sparse.segment (dualCuts 29) 40 40 41 57 31 64 := by
  apply Sparse.one
  decide +kernel

theorem left : Scan.checked (Sparse.band (dualCuts 29) 0 64) 40 40 41 57 = true :=
    Sparse.of_segment
    (Sparse.join 8 left8
    (Sparse.join 9 left9
    (Sparse.join 10 left10
    (Sparse.join 11 left11
    (Sparse.join 12 left12
    (Sparse.join 13 left13
    (Sparse.join 14 left14
    (Sparse.join 15 left15
    (Sparse.join 16 left16
    (Sparse.join 18 left18
    (Sparse.join 19 left19
    (Sparse.join 20 left20
    (Sparse.join 21 left21
    (Sparse.join 22 left22
    (Sparse.join 23 left23
    (Sparse.join 24 left24
    (Sparse.join 25 left25
    (Sparse.join 26 left26
    (Sparse.join 27 left27
    (Sparse.join 28 left28
    (Sparse.join 30 left30
    left64)))))))))))))))))))))

end SquareFold.Middle.DualCutScan
