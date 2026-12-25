module

public import SquareFold.Arc5R18

@[expose] public section
namespace SquareFold.Middle.ArcScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R19 : Sparse.segment (arcCut 27) 37 38 37 53 19 19 := by
  apply Sparse.one
  decide +kernel

theorem R20 : Sparse.segment (arcCut 27) 37 38 37 53 20 20 := by
  apply Sparse.one
  decide +kernel

theorem R21 : Sparse.segment (arcCut 27) 37 38 37 53 21 21 := by
  apply Sparse.one
  decide +kernel

theorem R22 : Sparse.segment (arcCut 27) 37 38 37 53 22 22 := by
  apply Sparse.one
  decide +kernel

theorem R23 : Sparse.segment (arcCut 27) 37 38 37 53 23 23 := by
  apply Sparse.one
  decide +kernel

theorem R24 : Sparse.segment (arcCut 27) 37 38 37 53 24 24 := by
  apply Sparse.one
  decide +kernel

theorem R25 : Sparse.segment (arcCut 27) 37 38 37 53 25 25 := by
  apply Sparse.one
  decide +kernel

theorem R26 : Sparse.segment (arcCut 27) 37 38 37 53 26 26 := by
  apply Sparse.one
  decide +kernel

theorem R27 : Sparse.segment (arcCut 27) 37 38 37 53 27 27 := by
  apply Sparse.one
  decide +kernel

theorem R28 : Sparse.segment (arcCut 27) 37 38 37 53 28 28 := by
  apply Sparse.one
  decide +kernel

theorem R29 : Sparse.segment (arcCut 27) 37 38 37 53 29 29 := by
  apply Sparse.one
  decide +kernel

theorem R30 : Sparse.segment (arcCut 27) 37 38 37 53 30 30 := by
  apply Sparse.one
  decide +kernel

theorem R31 : Sparse.segment (arcCut 27) 37 38 37 53 31 31 := by
  apply Sparse.one
  decide +kernel

theorem R32 : Sparse.segment (arcCut 27) 37 38 37 53 32 32 := by
  apply Sparse.one
  decide +kernel

theorem R35 : Sparse.segment (arcCut 27) 37 38 37 53 33 35 := by
  apply Sparse.one
  decide +kernel

theorem R64 : Sparse.segment (arcCut 27) 37 38 37 53 36 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (arcCut 27) 0 64) 37 38 37 53 = true :=
    Sparse.of_segment
    (Sparse.join 6 R6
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
    (Sparse.join 29 R29
    (Sparse.join 30 R30
    (Sparse.join 31 R31
    (Sparse.join 32 R32
    (Sparse.join 35 R35
    R64))))))))))))))))))))))))))))

end SquareFold.Middle.ArcScan
