module

public import SquareFold.Dozen2L16

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L17 : Sparse.segment (dozenCut 24) 33 33 33 47 17 17 := by
  apply cellsL 17
  all_goals as_aux_lemma => decide +kernel

theorem L18 : Sparse.segment (dozenCut 24) 33 33 33 47 18 18 := by
  apply cellsL 18
  all_goals as_aux_lemma => decide +kernel

theorem L19 : Sparse.segment (dozenCut 24) 33 33 33 47 19 19 := by
  apply cellsL 19
  all_goals as_aux_lemma => decide +kernel

theorem L20 : Sparse.segment (dozenCut 24) 33 33 33 47 20 20 := by
  apply cellsL 20
  all_goals as_aux_lemma => decide +kernel

theorem L21 : Sparse.segment (dozenCut 24) 33 33 33 47 21 21 := by
  apply Sparse.one
  decide +kernel

theorem L22 : Sparse.segment (dozenCut 24) 33 33 33 47 22 22 := by
  apply Sparse.one
  decide +kernel

theorem L23 : Sparse.segment (dozenCut 24) 33 33 33 47 23 23 := by
  apply Sparse.one
  decide +kernel

theorem L24 : Sparse.segment (dozenCut 24) 33 33 33 47 24 24 := by
  apply Sparse.one
  decide +kernel

theorem L25 : Sparse.segment (dozenCut 24) 33 33 33 47 25 25 := by
  apply Sparse.one
  decide +kernel

theorem L26 : Sparse.segment (dozenCut 24) 33 33 33 47 26 26 := by
  apply Sparse.one
  decide +kernel

theorem L27 : Sparse.segment (dozenCut 24) 33 33 33 47 27 27 := by
  apply Sparse.one
  decide +kernel

theorem L33 : Sparse.segment (dozenCut 24) 33 33 33 47 28 33 := by
  apply Sparse.one
  decide +kernel

theorem L64 : Sparse.segment (dozenCut 24) 33 33 33 47 34 64 := by
  apply Sparse.one
  decide +kernel

theorem equal : Scan.checked (Sparse.band (dozenCut 24) 0 64) 33 33 33 47 = true :=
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
    (Sparse.join 33 L33
    L64))))))))))))))))))))))))

end SquareFold.Middle.DozenScan
