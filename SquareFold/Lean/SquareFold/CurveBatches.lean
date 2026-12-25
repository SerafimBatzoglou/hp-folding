module

public import SquareFold.BandScan

/-! Directed mark intervals for request 41. -/
@[expose] public section
namespace SquareFold.Middle.Scan

set_option Elab.async false
set_option maxHeartbeats 12000000

theorem portion0 : segment curveReject 89 90 89 125 0 9 := by
  apply one
  decide +kernel

theorem portion10 : segment curveReject 89 90 89 125 10 11 := by
  apply one
  decide +kernel

theorem portion12 : segment curveReject 89 90 89 125 12 12 := by
  apply one
  decide +kernel

theorem portion13 : segment curveReject 89 90 89 125 13 13 := by
  apply one
  decide +kernel

theorem portion14 : segment curveReject 89 90 89 125 14 14 := by
  apply one
  decide +kernel

theorem portion15 : segment curveReject 89 90 89 125 15 15 := by
  apply one
  decide +kernel

theorem portion16 : segment curveReject 89 90 89 125 16 16 := by
  apply one
  decide +kernel

theorem portion17 : segment curveReject 89 90 89 125 17 17 := by
  apply one
  decide +kernel

theorem portion18 : segment curveReject 89 90 89 125 18 18 := by
  apply one
  decide +kernel

theorem portion19 : segment curveReject 89 90 89 125 19 19 := by
  apply one
  decide +kernel

theorem portion20 : segment curveReject 89 90 89 125 20 20 := by
  apply one
  decide +kernel

theorem portion21 : segment curveReject 89 90 89 125 21 21 := by
  apply one
  decide +kernel

theorem portion22 : segment curveReject 89 90 89 125 22 22 := by
  apply one
  decide +kernel

theorem portion23 : segment curveReject 89 90 89 125 23 23 := by
  apply one
  decide +kernel

theorem portion24 : segment curveReject 89 90 89 125 24 24 := by
  apply one
  decide +kernel

theorem portion25 : segment curveReject 89 90 89 125 25 25 := by
  apply one
  decide +kernel

theorem portion26 : segment curveReject 89 90 89 125 26 26 := by
  apply one
  decide +kernel

theorem portion27 : segment curveReject 89 90 89 125 27 27 := by
  apply one
  decide +kernel

theorem portion28 : segment curveReject 89 90 89 125 28 28 := by
  apply one
  decide +kernel

theorem portion29 : segment curveReject 89 90 89 125 29 29 := by
  apply one
  decide +kernel

theorem portion30 : segment curveReject 89 90 89 125 30 30 := by
  apply one
  decide +kernel

theorem portion31 : segment curveReject 89 90 89 125 31 64 := by
  apply one
  decide +kernel

theorem curve_table : both (chargeTest curveReject) 41 = true := by
  have a : checked (chargeTest curveReject) 89 89 90 125 = true := by decide +kernel
  have b : segment curveReject 89 90 89 125 0 64 :=
    (join 9 portion0
    (join 11 portion10
    (join 12 portion12
    (join 13 portion13
    (join 14 portion14
    (join 15 portion15
    (join 16 portion16
    (join 17 portion17
    (join 18 portion18
    (join 19 portion19
    (join 20 portion20
    (join 21 portion21
    (join 22 portion22
    (join 23 portion23
    (join 24 portion24
    (join 25 portion25
    (join 26 portion26
    (join 27 portion27
    (join 28 portion28
    (join 29 portion29
    (join 30 portion30
    portion31)))))))))))))))))))))
  exact Bool.and_eq_true_iff.mpr ⟨a,of_segment b⟩

end SquareFold.Middle.Scan
