module

public import SquareFold.TightTurn3L29

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L35 : Sparse.segment (tightTurnCut 25) 34 34 35 49 30 35 := by
  apply Sparse.one
  decide +kernel

theorem L64 : Sparse.segment (tightTurnCut 25) 34 34 35 49 36 64 := by
  apply Sparse.one
  decide +kernel

theorem left : Scan.checked (Sparse.band (tightTurnCut 25) 0 64) 34 34 35 49 = true :=
  Sparse.of_segment
    (Sparse.join 5 L5
    (Sparse.join 6 L6
    (Sparse.join 7 L7
    (Sparse.join 8 L8
    (Sparse.join 9 L9
    (Sparse.join 10 L10
    (Sparse.join 11 L11
    (Sparse.join 12 L12
    (Sparse.join 13 L13
    (Sparse.join 14 L14
    (Sparse.join 15 L15
    (Sparse.join 16 L16
    (Sparse.join 17 L17
    (Sparse.join 18 L18
    (Sparse.join 19 L19
    (Sparse.join 20 L20
    (Sparse.join 21 L21
    (Sparse.join 22 L22
    (Sparse.join 23 L23
    (Sparse.join 24 L24
    (Sparse.join 25 L25
    (Sparse.join 26 L26
    (Sparse.join 27 L27
    (Sparse.join 28 L28
    (Sparse.join 29 L29
    (Sparse.join 35 L35
    L64))))))))))))))))))))))))))

end SquareFold.Middle.TightTurnScan
