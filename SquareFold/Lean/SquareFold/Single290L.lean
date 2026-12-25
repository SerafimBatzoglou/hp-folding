module

public import SquareFold.Single290L15

@[expose] public section
namespace SquareFold.Middle.SingleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem L16 : Sparse.segment (singleCut 22) 30 30 31 43 16 16 := by
  apply Sparse.one
  decide +kernel

theorem L17 : Sparse.segment (singleCut 22) 30 30 31 43 17 17 := by
  apply Sparse.one
  decide +kernel

theorem L18 : Sparse.segment (singleCut 22) 30 30 31 43 18 18 := by
  apply Sparse.one
  decide +kernel

theorem L19 : Sparse.segment (singleCut 22) 30 30 31 43 19 19 := by
  apply Sparse.one
  decide +kernel

theorem L20 : Sparse.segment (singleCut 22) 30 30 31 43 20 20 := by
  apply Sparse.one
  decide +kernel

theorem L21 : Sparse.segment (singleCut 22) 30 30 31 43 21 21 := by
  apply Sparse.one
  decide +kernel

theorem L22 : Sparse.segment (singleCut 22) 30 30 31 43 22 22 := by
  apply Sparse.one
  decide +kernel

theorem L23 : Sparse.segment (singleCut 22) 30 30 31 43 23 23 := by
  apply Sparse.one
  decide +kernel

theorem L24 : Sparse.segment (singleCut 22) 30 30 31 43 24 24 := by
  apply Sparse.one
  decide +kernel

theorem L25 : Sparse.segment (singleCut 22) 30 30 31 43 25 25 := by
  apply Sparse.one
  decide +kernel

theorem L26 : Sparse.segment (singleCut 22) 30 30 31 43 26 26 := by
  apply Sparse.one
  decide +kernel

theorem L27 : Sparse.segment (singleCut 22) 30 30 31 43 27 27 := by
  apply Sparse.one
  decide +kernel

theorem L28 : Sparse.segment (singleCut 22) 30 30 31 43 28 28 := by
  apply Sparse.one
  decide +kernel

theorem L30 : Sparse.segment (singleCut 22) 30 30 31 43 29 30 := by
  apply Sparse.one
  decide +kernel

theorem L64 : Sparse.segment (singleCut 22) 30 30 31 43 31 64 := by
  apply Sparse.one
  decide +kernel

theorem left : Scan.checked (Sparse.band (singleCut 22) 0 64) 30 30 31 43 = true :=
    Sparse.of_segment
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
    (Sparse.join 30 L30
    L64)))))))))))))))))))))))

end SquareFold.Middle.SingleScan
