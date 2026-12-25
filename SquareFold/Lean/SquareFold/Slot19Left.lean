module

public import SquareFold.Slot19High

@[expose] public section
namespace SquareFold.Middle.SlotScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem left : Scan.checked (Sparse.band (slots 41) 0 64) 57 57 58 81 = true := by
  apply Sparse.bands <;> decide +kernel

end SquareFold.Middle.SlotScan
