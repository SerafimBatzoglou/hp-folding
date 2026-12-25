module

public import SquareFold.DualCut7Mid

@[expose] public section
namespace SquareFold.Middle.DualCutScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem band14 : Sparse.segment (dualCuts 29) 40 41 40 57 14 14 := by
  apply Sparse.one
  decide +kernel

private theorem band15 : Sparse.segment (dualCuts 29) 40 41 40 57 15 15 := by
  apply Sparse.one
  decide +kernel

private theorem band16 : Sparse.segment (dualCuts 29) 40 41 40 57 16 16 := by
  apply Sparse.one
  decide +kernel

private theorem band18 : Sparse.segment (dualCuts 29) 40 41 40 57 17 18 := by
  apply Sparse.one
  decide +kernel

private theorem band19 : Sparse.segment (dualCuts 29) 40 41 40 57 19 19 := by
  apply Sparse.one
  decide +kernel

private theorem band20 : Sparse.segment (dualCuts 29) 40 41 40 57 20 20 := by
  apply Sparse.one
  decide +kernel

private theorem band21 : Sparse.segment (dualCuts 29) 40 41 40 57 21 21 := by
  apply Sparse.one
  decide +kernel

private theorem band22 : Sparse.segment (dualCuts 29) 40 41 40 57 22 22 := by
  apply Sparse.one
  decide +kernel

private theorem band23 : Sparse.segment (dualCuts 29) 40 41 40 57 23 23 := by
  apply Sparse.one
  decide +kernel

private theorem band24 : Sparse.segment (dualCuts 29) 40 41 40 57 24 24 := by
  apply Sparse.one
  decide +kernel

private theorem band25 : Sparse.segment (dualCuts 29) 40 41 40 57 25 25 := by
  apply Sparse.one
  decide +kernel

private theorem band26 : Sparse.segment (dualCuts 29) 40 41 40 57 26 26 := by
  apply Sparse.one
  decide +kernel

private theorem band27 : Sparse.segment (dualCuts 29) 40 41 40 57 27 27 := by
  apply Sparse.one
  decide +kernel

private theorem band28 : Sparse.segment (dualCuts 29) 40 41 40 57 28 28 := by
  apply Sparse.one
  decide +kernel

private theorem band30 : Sparse.segment (dualCuts 29) 40 41 40 57 29 30 := by
  apply Sparse.one
  decide +kernel

private theorem band64 : Sparse.segment (dualCuts 29) 40 41 40 57 31 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (dualCuts 29) 0 64) 40 41 40 57 = true :=
    Sparse.of_segment
    (Sparse.join 8 band8
    (Sparse.join 9 band9
    (Sparse.join 10 band10
    (Sparse.join 11 band11
    (Sparse.join 12 band12
    (Sparse.join 13 band13
    (Sparse.join 14 band14
    (Sparse.join 15 band15
    (Sparse.join 16 band16
    (Sparse.join 18 band18
    (Sparse.join 19 band19
    (Sparse.join 20 band20
    (Sparse.join 21 band21
    (Sparse.join 22 band22
    (Sparse.join 23 band23
    (Sparse.join 24 band24
    (Sparse.join 25 band25
    (Sparse.join 26 band26
    (Sparse.join 27 band27
    (Sparse.join 28 band28
    (Sparse.join 30 band30
    band64)))))))))))))))))))))

theorem case7 : test 7 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.DualCutScan
