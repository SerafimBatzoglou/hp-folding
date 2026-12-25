module

public import SquareFold.Single290R15

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R16 : Sparse.segment (singleCut 22) 30 31 30 43 16 16 := by
  apply Sparse.one
  decide +kernel

theorem R17 : Sparse.segment (singleCut 22) 30 31 30 43 17 17 := by
  apply Sparse.one
  decide +kernel

theorem R18 : Sparse.segment (singleCut 22) 30 31 30 43 18 18 := by
  apply Sparse.one
  decide +kernel

theorem R19 : Sparse.segment (singleCut 22) 30 31 30 43 19 19 := by
  apply Sparse.one
  decide +kernel

theorem R20 : Sparse.segment (singleCut 22) 30 31 30 43 20 20 := by
  apply Sparse.one
  decide +kernel

theorem R21 : Sparse.segment (singleCut 22) 30 31 30 43 21 21 := by
  apply Sparse.one
  decide +kernel

theorem R22 : Sparse.segment (singleCut 22) 30 31 30 43 22 22 := by
  apply Sparse.one
  decide +kernel

theorem R23 : Sparse.segment (singleCut 22) 30 31 30 43 23 23 := by
  apply Sparse.one
  decide +kernel

theorem R24 : Sparse.segment (singleCut 22) 30 31 30 43 24 24 := by
  apply Sparse.one
  decide +kernel

theorem R25 : Sparse.segment (singleCut 22) 30 31 30 43 25 25 := by
  apply Sparse.one
  decide +kernel

theorem R26 : Sparse.segment (singleCut 22) 30 31 30 43 26 26 := by
  apply Sparse.one
  decide +kernel

theorem R27 : Sparse.segment (singleCut 22) 30 31 30 43 27 27 := by
  apply Sparse.one
  decide +kernel

theorem R28 : Sparse.segment (singleCut 22) 30 31 30 43 28 28 := by
  apply Sparse.one
  decide +kernel

theorem R30 : Sparse.segment (singleCut 22) 30 31 30 43 29 30 := by
  apply Sparse.one
  decide +kernel

theorem R64 : Sparse.segment (singleCut 22) 30 31 30 43 31 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (singleCut 22) 0 64) 30 31 30 43 = true :=
    Sparse.of_segment
    (Sparse.join 7 R7
    (Sparse.join 8 R8
    (Sparse.join 9 R9
    (Sparse.join 10 R10
    (Sparse.join 11 R11
    (Sparse.join 12 R12
    (Sparse.join 13 R13
    (Sparse.join 14 R14
    (Sparse.join 15 R15
    (Sparse.join 16 R16
    (Sparse.join 17 R17
    (Sparse.join 18 R18
    (Sparse.join 19 R19
    (Sparse.join 20 R20
    (Sparse.join 21 R21
    (Sparse.join 22 R22
    (Sparse.join 23 R23
    (Sparse.join 24 R24
    (Sparse.join 25 R25
    (Sparse.join 26 R26
    (Sparse.join 27 R27
    (Sparse.join 28 R28
    (Sparse.join 30 R30
    R64)))))))))))))))))))))))

end SquareFold.Middle.SingleScan
