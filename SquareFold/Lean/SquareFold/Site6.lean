module

public import SquareFold.SiteScan

@[expose] public section
namespace SquareFold.Middle.SiteScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem band8 : Sparse.segment (halves 28) 39 39 39 55 0 8 := by
  apply Sparse.one
  decide +kernel

private theorem band9 : Sparse.segment (halves 28) 39 39 39 55 9 9 := by
  apply Sparse.one
  decide +kernel

private theorem band10 : Sparse.segment (halves 28) 39 39 39 55 10 10 := by
  apply Sparse.one
  decide +kernel

private theorem band11 : Sparse.segment (halves 28) 39 39 39 55 11 11 := by
  apply Sparse.one
  decide +kernel

private theorem band12 : Sparse.segment (halves 28) 39 39 39 55 12 12 := by
  apply Sparse.one
  decide +kernel

private theorem band13 : Sparse.segment (halves 28) 39 39 39 55 13 13 := by
  apply Sparse.one
  decide +kernel

private theorem band14 : Sparse.segment (halves 28) 39 39 39 55 14 14 := by
  apply Sparse.one
  decide +kernel

private theorem band15 : Sparse.segment (halves 28) 39 39 39 55 15 15 := by
  apply Sparse.one
  decide +kernel

private theorem band16 : Sparse.segment (halves 28) 39 39 39 55 16 16 := by
  apply Sparse.one
  decide +kernel

private theorem band18 : Sparse.segment (halves 28) 39 39 39 55 17 18 := by
  apply Sparse.one
  decide +kernel

private theorem band19 : Sparse.segment (halves 28) 39 39 39 55 19 19 := by
  apply Sparse.one
  decide +kernel

private theorem band20 : Sparse.segment (halves 28) 39 39 39 55 20 20 := by
  apply Sparse.one
  decide +kernel

private theorem band21 : Sparse.segment (halves 28) 39 39 39 55 21 21 := by
  apply Sparse.one
  decide +kernel

private theorem band22 : Sparse.segment (halves 28) 39 39 39 55 22 22 := by
  apply Sparse.one
  decide +kernel

private theorem band23 : Sparse.segment (halves 28) 39 39 39 55 23 23 := by
  apply Sparse.one
  decide +kernel

private theorem band24 : Sparse.segment (halves 28) 39 39 39 55 24 24 := by
  apply Sparse.one
  decide +kernel

private theorem band25 : Sparse.segment (halves 28) 39 39 39 55 25 25 := by
  apply Sparse.one
  decide +kernel

private theorem band26 : Sparse.segment (halves 28) 39 39 39 55 26 26 := by
  apply Sparse.one
  decide +kernel

private theorem band27 : Sparse.segment (halves 28) 39 39 39 55 27 27 := by
  apply Sparse.one
  decide +kernel

private theorem band28 : Sparse.segment (halves 28) 39 39 39 55 28 28 := by
  apply Sparse.one
  decide +kernel

private theorem band30 : Sparse.segment (halves 28) 39 39 39 55 29 30 := by
  apply Sparse.one
  decide +kernel

private theorem band64 : Sparse.segment (halves 28) 39 39 39 55 31 64 := by
  apply Sparse.one
  decide +kernel

theorem case6 : test 6 = true := by
  have h : Scan.checked (Sparse.band (halves 28) 0 64) 39 39 39 55 = true :=
    Sparse.of_segment
    (Sparse.join 8 band8
    (Sparse.join 9 band9
    (Sparse.join 10 band10
    (Sparse.join 11 band11
    (Sparse.join 12 band12
    (Sparse.join 13 band13
    (Sparse.join 14 band14
    (Sparse.join 15 band15
    (Sparse.join 16 band16
    (Sparse.join 18 band18
    (Sparse.join 19 band19
    (Sparse.join 20 band20
    (Sparse.join 21 band21
    (Sparse.join 22 band22
    (Sparse.join 23 band23
    (Sparse.join 24 band24
    (Sparse.join 25 band25
    (Sparse.join 26 band26
    (Sparse.join 27 band27
    (Sparse.join 28 band28
    (Sparse.join 30 band30
    band64)))))))))))))))))))))
  exact Bool.and_eq_true_iff.mpr ⟨h,h⟩

end SquareFold.Middle.SiteScan
