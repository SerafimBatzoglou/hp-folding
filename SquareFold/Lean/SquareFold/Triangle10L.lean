module

public import SquareFold.Triangle10L21

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L22 : Sparse.segment (triangleCut 32) 44 44 45 63 22 22 := by
  apply cellsL 22
  all_goals as_aux_lemma => decide +kernel

theorem L23 : Sparse.segment (triangleCut 32) 44 44 45 63 23 23 := by
  apply cellsL 23
  all_goals as_aux_lemma => decide +kernel

theorem L24 : Sparse.segment (triangleCut 32) 44 44 45 63 24 24 := by
  apply cellsL 24
  all_goals as_aux_lemma => decide +kernel

theorem L25 : Sparse.segment (triangleCut 32) 44 44 45 63 25 25 := by
  apply Sparse.one
  decide +kernel

theorem L26 : Sparse.segment (triangleCut 32) 44 44 45 63 26 26 := by
  apply Sparse.one
  decide +kernel

theorem L27 : Sparse.segment (triangleCut 32) 44 44 45 63 27 27 := by
  apply Sparse.one
  decide +kernel

theorem L28 : Sparse.segment (triangleCut 32) 44 44 45 63 28 28 := by
  apply Sparse.one
  decide +kernel

theorem L29 : Sparse.segment (triangleCut 32) 44 44 45 63 29 29 := by
  apply Sparse.one
  decide +kernel

theorem L30 : Sparse.segment (triangleCut 32) 44 44 45 63 30 30 := by
  apply Sparse.one
  decide +kernel

theorem L31 : Sparse.segment (triangleCut 32) 44 44 45 63 31 31 := by
  apply Sparse.one
  decide +kernel

theorem L32 : Sparse.segment (triangleCut 32) 44 44 45 63 32 32 := by
  apply Sparse.one
  decide +kernel

theorem L33 : Sparse.segment (triangleCut 32) 44 44 45 63 33 33 := by
  apply Sparse.one
  decide +kernel

theorem L34 : Sparse.segment (triangleCut 32) 44 44 45 63 34 34 := by
  apply Sparse.one
  decide +kernel

theorem L39 : Sparse.segment (triangleCut 32) 44 44 45 63 35 39 := by
  apply Sparse.one
  decide +kernel

theorem L64 : Sparse.segment (triangleCut 32) 44 44 45 63 40 64 := by
  apply Sparse.one
  decide +kernel

theorem left : Scan.checked (Sparse.band (triangleCut 32) 0 64) 44 44 45 63 = true :=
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
    (Sparse.join 30 L30
    (Sparse.join 31 L31
    (Sparse.join 32 L32
    (Sparse.join 33 L33
    (Sparse.join 34 L34
    (Sparse.join 39 L39
    L64)))))))))))))))))))))))))))))))

end SquareFold.Middle.TriangleScan
