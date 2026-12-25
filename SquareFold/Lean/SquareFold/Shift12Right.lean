module

public import SquareFold.Shift12Q18

@[expose] public section
namespace SquareFold.Middle.ShiftScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r12_19 : Sparse.segment (offsetCuts 34) 47 48 47 67 19 19 := by
  apply Sparse.one
  decide +kernel

theorem r12_20 : Sparse.segment (offsetCuts 34) 47 48 47 67 20 20 := by
  apply Sparse.one
  decide +kernel

theorem r12_21 : Sparse.segment (offsetCuts 34) 47 48 47 67 21 21 := by
  apply Sparse.one
  decide +kernel

theorem r12_22 : Sparse.segment (offsetCuts 34) 47 48 47 67 22 22 := by
  apply Sparse.one
  decide +kernel

theorem r12_23 : Sparse.segment (offsetCuts 34) 47 48 47 67 23 23 := by
  apply Sparse.one
  decide +kernel

theorem r12_24 : Sparse.segment (offsetCuts 34) 47 48 47 67 24 24 := by
  apply Sparse.one
  decide +kernel

theorem r12_25 : Sparse.segment (offsetCuts 34) 47 48 47 67 25 25 := by
  apply Sparse.one
  decide +kernel

theorem r12_26 : Sparse.segment (offsetCuts 34) 47 48 47 67 26 26 := by
  apply Sparse.one
  decide +kernel

theorem r12_27 : Sparse.segment (offsetCuts 34) 47 48 47 67 27 27 := by
  apply Sparse.one
  decide +kernel

theorem r12_28 : Sparse.segment (offsetCuts 34) 47 48 47 67 28 28 := by
  apply Sparse.one
  decide +kernel

theorem r12_30 : Sparse.segment (offsetCuts 34) 47 48 47 67 29 30 := by
  apply Sparse.one
  decide +kernel

theorem r12_64 : Sparse.segment (offsetCuts 34) 47 48 47 67 31 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (offsetCuts 34) 0 64) 47 48 47 67 = true :=
    Sparse.of_segment
    (Sparse.join 7 r12_7
    (Sparse.join 8 r12_8
    (Sparse.join 9 r12_9
    (Sparse.join 10 r12_10
    (Sparse.join 11 r12_11
    (Sparse.join 12 r12_12
    (Sparse.join 13 r12_13
    (Sparse.join 14 r12_14
    (Sparse.join 15 r12_15
    (Sparse.join 16 r12_16
    (Sparse.join 17 r12_17
    (Sparse.join 18 r12_18
    (Sparse.join 19 r12_19
    (Sparse.join 20 r12_20
    (Sparse.join 21 r12_21
    (Sparse.join 22 r12_22
    (Sparse.join 23 r12_23
    (Sparse.join 24 r12_24
    (Sparse.join 25 r12_25
    (Sparse.join 26 r12_26
    (Sparse.join 27 r12_27
    (Sparse.join 28 r12_28
    (Sparse.join 30 r12_30
    r12_64)))))))))))))))))))))))

end SquareFold.Middle.ShiftScan
