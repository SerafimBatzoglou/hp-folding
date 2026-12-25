module

public import SquareFold.Return11Q17

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem r11_18 : Sparse.segment (returns 33) 46 46 46 65 18 18 := by
  apply Sparse.one
  decide +kernel

theorem r11_19 : Sparse.segment (returns 33) 46 46 46 65 19 19 := by
  apply Sparse.one
  decide +kernel

theorem r11_20 : Sparse.segment (returns 33) 46 46 46 65 20 20 := by
  apply Sparse.one
  decide +kernel

theorem r11_21 : Sparse.segment (returns 33) 46 46 46 65 21 21 := by
  apply Sparse.one
  decide +kernel

theorem r11_22 : Sparse.segment (returns 33) 46 46 46 65 22 22 := by
  apply Sparse.one
  decide +kernel

theorem r11_23 : Sparse.segment (returns 33) 46 46 46 65 23 23 := by
  apply Sparse.one
  decide +kernel

theorem r11_24 : Sparse.segment (returns 33) 46 46 46 65 24 24 := by
  apply Sparse.one
  decide +kernel

theorem r11_25 : Sparse.segment (returns 33) 46 46 46 65 25 25 := by
  apply Sparse.one
  decide +kernel

theorem r11_26 : Sparse.segment (returns 33) 46 46 46 65 26 26 := by
  apply Sparse.one
  decide +kernel

theorem r11_27 : Sparse.segment (returns 33) 46 46 46 65 27 27 := by
  apply Sparse.one
  decide +kernel

theorem r11_28 : Sparse.segment (returns 33) 46 46 46 65 28 28 := by
  apply Sparse.one
  decide +kernel

theorem r11_30 : Sparse.segment (returns 33) 46 46 46 65 29 30 := by
  apply Sparse.one
  decide +kernel

theorem r11_64 : Sparse.segment (returns 33) 46 46 46 65 31 64 := by
  apply Sparse.one
  decide +kernel

theorem case11 : test 11 = true := by
  have h : Scan.checked (Sparse.band (returns 33) 0 64) 46 46 46 65 = true :=
    Sparse.of_segment
    (Sparse.join 7 r11_7
    (Sparse.join 8 r11_8
    (Sparse.join 9 r11_9
    (Sparse.join 10 r11_10
    (Sparse.join 11 r11_11
    (Sparse.join 12 r11_12
    (Sparse.join 13 r11_13
    (Sparse.join 14 r11_14
    (Sparse.join 15 r11_15
    (Sparse.join 16 r11_16
    (Sparse.join 17 r11_17
    (Sparse.join 18 r11_18
    (Sparse.join 19 r11_19
    (Sparse.join 20 r11_20
    (Sparse.join 21 r11_21
    (Sparse.join 22 r11_22
    (Sparse.join 23 r11_23
    (Sparse.join 24 r11_24
    (Sparse.join 25 r11_25
    (Sparse.join 26 r11_26
    (Sparse.join 27 r11_27
    (Sparse.join 28 r11_28
    (Sparse.join 30 r11_30
    r11_64)))))))))))))))))))))))
  exact Bool.and_eq_true_iff.mpr ⟨h,h⟩

end SquareFold.Middle.ReturnScan
