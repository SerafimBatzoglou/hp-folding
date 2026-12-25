module

public import SquareFold.Shift12L18

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem l12_19 : Sparse.segment (offsetCuts 34) 47 47 48 67 19 19 := by
  apply Sparse.one
  decide +kernel

theorem l12_20 : Sparse.segment (offsetCuts 34) 47 47 48 67 20 20 := by
  apply Sparse.one
  decide +kernel

theorem l12_21 : Sparse.segment (offsetCuts 34) 47 47 48 67 21 21 := by
  apply Sparse.one
  decide +kernel

theorem l12_22 : Sparse.segment (offsetCuts 34) 47 47 48 67 22 22 := by
  apply Sparse.one
  decide +kernel

theorem l12_23 : Sparse.segment (offsetCuts 34) 47 47 48 67 23 23 := by
  apply Sparse.one
  decide +kernel

theorem l12_24 : Sparse.segment (offsetCuts 34) 47 47 48 67 24 24 := by
  apply Sparse.one
  decide +kernel

theorem l12_25 : Sparse.segment (offsetCuts 34) 47 47 48 67 25 25 := by
  apply Sparse.one
  decide +kernel

theorem l12_26 : Sparse.segment (offsetCuts 34) 47 47 48 67 26 26 := by
  apply Sparse.one
  decide +kernel

theorem l12_27 : Sparse.segment (offsetCuts 34) 47 47 48 67 27 27 := by
  apply Sparse.one
  decide +kernel

theorem l12_28 : Sparse.segment (offsetCuts 34) 47 47 48 67 28 28 := by
  apply Sparse.one
  decide +kernel

theorem l12_30 : Sparse.segment (offsetCuts 34) 47 47 48 67 29 30 := by
  apply Sparse.one
  decide +kernel

theorem l12_64 : Sparse.segment (offsetCuts 34) 47 47 48 67 31 64 := by
  apply Sparse.one
  decide +kernel

theorem left : Scan.checked (Sparse.band (offsetCuts 34) 0 64) 47 47 48 67 = true :=
    Sparse.of_segment
    (Sparse.join 7 l12_7
    (Sparse.join 8 l12_8
    (Sparse.join 9 l12_9
    (Sparse.join 10 l12_10
    (Sparse.join 11 l12_11
    (Sparse.join 12 l12_12
    (Sparse.join 13 l12_13
    (Sparse.join 14 l12_14
    (Sparse.join 15 l12_15
    (Sparse.join 16 l12_16
    (Sparse.join 17 l12_17
    (Sparse.join 18 l12_18
    (Sparse.join 19 l12_19
    (Sparse.join 20 l12_20
    (Sparse.join 21 l12_21
    (Sparse.join 22 l12_22
    (Sparse.join 23 l12_23
    (Sparse.join 24 l12_24
    (Sparse.join 25 l12_25
    (Sparse.join 26 l12_26
    (Sparse.join 27 l12_27
    (Sparse.join 28 l12_28
    (Sparse.join 30 l12_30
    l12_64)))))))))))))))))))))))

theorem case12 : test 12 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.ShiftScan
