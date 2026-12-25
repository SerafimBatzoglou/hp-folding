module

public import SquareFold.SlotScan

@[expose] public section
namespace SquareFold.Middle.SlotScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem band10 : Sparse.segment (slots 41) 57 58 57 81 0 10 := by
  apply Sparse.one
  decide +kernel

theorem band11 : Sparse.segment (slots 41) 57 58 57 81 11 11 := by
  apply Sparse.one
  decide +kernel

end SquareFold.Middle.SlotScan
