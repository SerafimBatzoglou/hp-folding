module

public import SquareFold.TightTurn3R29

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R35 : Sparse.segment (tightTurnCut 25) 34 35 34 49 30 35 := by
  apply Sparse.one
  decide +kernel

theorem R64 : Sparse.segment (tightTurnCut 25) 34 35 34 49 36 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (tightTurnCut 25) 0 64) 34 35 34 49 = true :=
  Sparse.of_segment
    (Sparse.join 5 R5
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
    (Sparse.join 35 R35
    R64))))))))))))))))))))))))))

end SquareFold.Middle.TightTurnScan
