module

public import SquareFold.Link4Q16

@[expose] public section
namespace SquareFold.Middle.LinkScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r4_17 : Sparse.segment (linked 26) 36 36 36 51 17 17 := by
  apply Sparse.one
  decide +kernel

theorem r4_18 : Sparse.segment (linked 26) 36 36 36 51 18 18 := by
  apply Sparse.one
  decide +kernel

theorem r4_19 : Sparse.segment (linked 26) 36 36 36 51 19 19 := by
  apply Sparse.one
  decide +kernel

theorem r4_20 : Sparse.segment (linked 26) 36 36 36 51 20 20 := by
  apply Sparse.one
  decide +kernel

theorem r4_21 : Sparse.segment (linked 26) 36 36 36 51 21 21 := by
  apply Sparse.one
  decide +kernel

theorem r4_22 : Sparse.segment (linked 26) 36 36 36 51 22 22 := by
  apply Sparse.one
  decide +kernel

theorem r4_23 : Sparse.segment (linked 26) 36 36 36 51 23 23 := by
  apply Sparse.one
  decide +kernel

theorem r4_24 : Sparse.segment (linked 26) 36 36 36 51 24 24 := by
  apply Sparse.one
  decide +kernel

theorem r4_25 : Sparse.segment (linked 26) 36 36 36 51 25 25 := by
  apply Sparse.one
  decide +kernel

theorem r4_26 : Sparse.segment (linked 26) 36 36 36 51 26 26 := by
  apply Sparse.one
  decide +kernel

theorem r4_27 : Sparse.segment (linked 26) 36 36 36 51 27 27 := by
  apply Sparse.one
  decide +kernel

theorem r4_28 : Sparse.segment (linked 26) 36 36 36 51 28 28 := by
  apply Sparse.one
  decide +kernel

theorem r4_30 : Sparse.segment (linked 26) 36 36 36 51 29 30 := by
  apply Sparse.one
  decide +kernel

theorem r4_64 : Sparse.segment (linked 26) 36 36 36 51 31 64 := by
  apply Sparse.one
  decide +kernel

theorem case4 : test 4 = true := by
  have h : Scan.checked (Sparse.band (linked 26) 0 64) 36 36 36 51 = true :=
    Sparse.of_segment
    (Sparse.join 7 r4_7
    (Sparse.join 8 r4_8
    (Sparse.join 9 r4_9
    (Sparse.join 10 r4_10
    (Sparse.join 11 r4_11
    (Sparse.join 12 r4_12
    (Sparse.join 13 r4_13
    (Sparse.join 14 r4_14
    (Sparse.join 15 r4_15
    (Sparse.join 16 r4_16
    (Sparse.join 17 r4_17
    (Sparse.join 18 r4_18
    (Sparse.join 19 r4_19
    (Sparse.join 20 r4_20
    (Sparse.join 21 r4_21
    (Sparse.join 22 r4_22
    (Sparse.join 23 r4_23
    (Sparse.join 24 r4_24
    (Sparse.join 25 r4_25
    (Sparse.join 26 r4_26
    (Sparse.join 27 r4_27
    (Sparse.join 28 r4_28
    (Sparse.join 30 r4_30
    r4_64)))))))))))))))))))))))
  exact Bool.and_eq_true_iff.mpr ⟨h,h⟩

end SquareFold.Middle.LinkScan
