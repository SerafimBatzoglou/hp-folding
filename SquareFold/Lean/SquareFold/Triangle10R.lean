module

public import SquareFold.Triangle10R30

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem R31 : Sparse.segment (triangleCut 32) 44 45 44 63 31 31 := by
  apply cellsR 31
  all_goals as_aux_lemma => decide +kernel

theorem R32 : Sparse.segment (triangleCut 32) 44 45 44 63 32 32 := by
  apply cellsR 32
  all_goals as_aux_lemma => decide +kernel

theorem R33 : Sparse.segment (triangleCut 32) 44 45 44 63 33 33 := by
  apply cellsR 33
  all_goals as_aux_lemma => decide +kernel

theorem R34 : Sparse.segment (triangleCut 32) 44 45 44 63 34 34 := by
  apply cellsR 34
  all_goals as_aux_lemma => decide +kernel

theorem R39 : Sparse.segment (triangleCut 32) 44 45 44 63 35 39 := by
  apply Sparse.one
  decide +kernel

theorem R64 : Sparse.segment (triangleCut 32) 44 45 44 63 40 64 := by
  apply Sparse.one
  decide +kernel

theorem right : Scan.checked (Sparse.band (triangleCut 32) 0 64) 44 45 44 63 = true :=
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
    (Sparse.join 30 R30
    (Sparse.join 31 R31
    (Sparse.join 32 R32
    (Sparse.join 33 R33
    (Sparse.join 34 R34
    (Sparse.join 39 R39
    R64)))))))))))))))))))))))))))))))

end SquareFold.Middle.TriangleScan
