module

public import SquareFold.BandScan
public import SquareFold.PairedTable

/-! The original batches plus request 40. -/
@[expose] public section
namespace SquareFold.Middle

set_option Elab.async false
set_option maxHeartbeats 12000000 in
theorem trim_segment : Scan.checked (chargeTest trimReject) 88 88 88 123 = true := by
  apply Scan.bands <;> decide +kernel

theorem trim_table : Scan.both (chargeTest trimReject) 40 = true := by
  exact Bool.and_eq_true_iff.mpr ⟨trim_segment,trim_segment⟩

def afterTrim (i : Fin 292) := afterPaired i && decide (i ≠ 40)

theorem trim_list :
    ((List.finRange 292).filter afterTrim).map Fin.val =
      List.range 26 ++ [29,30,31,32,39,41,290,291] :=
  by decide +kernel

theorem afterTrim_count :
    ((List.finRange 292).filter afterTrim).length = 34 ∧
    ((List.finRange 292).filter fun i => !afterTrim i).length = 258 := by decide +kernel

end SquareFold.Middle
