module

public import SquareFold.BlockScreen
public import SquareFold.BandScan

/-! Conditional numerical checks. Using these for actual words
requires a proof of the blockCap hypothesis. -/
@[expose] public section
namespace SquareFold.Middle

set_option Elab.async false
set_option maxHeartbeats 15000000

theorem block24 : blockTest 24 = true := by
  unfold blockTest Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Scan.bands <;> decide +kernel

theorem block31 : blockTest 31 = true := by
  unfold blockTest Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Scan.bands <;> decide +kernel

theorem block32 : blockTest 32 = true := by
  unfold blockTest Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Scan.bands <;> decide +kernel

theorem block39 : blockTest 39 = true := by
  unfold blockTest Scan.both
  apply Bool.and_eq_true_iff.mpr
  constructor <;> apply Scan.bands <;> decide +kernel

end SquareFold.Middle
