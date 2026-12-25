module

public import SquareFold.SlotScan

@[expose] public section
namespace SquareFold.Middle.SlotScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem band12 : Sparse.segment (slots 41) 57 58 57 81 12 12 := by
  apply Sparse.one
  decide +kernel

theorem band13 : Sparse.segment (slots 41) 57 58 57 81 13 13 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.SlotScan
