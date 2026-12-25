module

public import SquareFold.WideArc9Q21

@[expose] public section
namespace SquareFold.Middle.WideArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem q22 : Sparse.segment (wideArcCut 31) 43 43 43 61 22 22 := by
  apply Sparse.one
  decide +kernel

theorem q23 : Sparse.segment (wideArcCut 31) 43 43 43 61 23 23 := by
  apply Sparse.one
  decide +kernel

theorem q24 : Sparse.segment (wideArcCut 31) 43 43 43 61 24 24 := by
  apply Sparse.one
  decide +kernel

theorem q25 : Sparse.segment (wideArcCut 31) 43 43 43 61 25 25 := by
  apply Sparse.one
  decide +kernel

theorem q26 : Sparse.segment (wideArcCut 31) 43 43 43 61 26 26 := by
  apply Sparse.one
  decide +kernel

theorem q27 : Sparse.segment (wideArcCut 31) 43 43 43 61 27 27 := by
  apply Sparse.one
  decide +kernel

theorem q28 : Sparse.segment (wideArcCut 31) 43 43 43 61 28 28 := by
  apply Sparse.one
  decide +kernel

theorem q29 : Sparse.segment (wideArcCut 31) 43 43 43 61 29 29 := by
  apply Sparse.one
  decide +kernel

theorem q30 : Sparse.segment (wideArcCut 31) 43 43 43 61 30 30 := by
  apply Sparse.one
  decide +kernel

theorem q31 : Sparse.segment (wideArcCut 31) 43 43 43 61 31 31 := by
  apply Sparse.one
  decide +kernel

theorem q32 : Sparse.segment (wideArcCut 31) 43 43 43 61 32 32 := by
  apply Sparse.one
  decide +kernel

theorem q33 : Sparse.segment (wideArcCut 31) 43 43 43 61 33 33 := by
  apply Sparse.one
  decide +kernel

theorem q34 : Sparse.segment (wideArcCut 31) 43 43 43 61 34 34 := by
  apply Sparse.one
  decide +kernel

theorem q35 : Sparse.segment (wideArcCut 31) 43 43 43 61 35 35 := by
  apply Sparse.one
  decide +kernel

theorem q39 : Sparse.segment (wideArcCut 31) 43 43 43 61 36 39 := by
  apply Sparse.one
  decide +kernel

theorem q64 : Sparse.segment (wideArcCut 31) 43 43 43 61 40 64 := by
  apply Sparse.one
  decide +kernel

theorem equal : Scan.checked (Sparse.band (wideArcCut 31) 0 64) 43 43 43 61 = true :=
    Sparse.of_segment
    (Sparse.join 5 q5
    (Sparse.join 6 q6
    (Sparse.join 7 q7
    (Sparse.join 8 q8
    (Sparse.join 9 q9
    (Sparse.join 10 q10
    (Sparse.join 11 q11
    (Sparse.join 12 q12
    (Sparse.join 13 q13
    (Sparse.join 14 q14
    (Sparse.join 15 q15
    (Sparse.join 16 q16
    (Sparse.join 17 q17
    (Sparse.join 18 q18
    (Sparse.join 19 q19
    (Sparse.join 20 q20
    (Sparse.join 21 q21
    (Sparse.join 22 q22
    (Sparse.join 23 q23
    (Sparse.join 24 q24
    (Sparse.join 25 q25
    (Sparse.join 26 q26
    (Sparse.join 27 q27
    (Sparse.join 28 q28
    (Sparse.join 29 q29
    (Sparse.join 30 q30
    (Sparse.join 31 q31
    (Sparse.join 32 q32
    (Sparse.join 33 q33
    (Sparse.join 34 q34
    (Sparse.join 35 q35
    (Sparse.join 39 q39
    q64))))))))))))))))))))))))))))))))

theorem case9 : test 9 = true := Bool.and_eq_true_iff.mpr ⟨equal,equal⟩

end SquareFold.Middle.WideArcScan
