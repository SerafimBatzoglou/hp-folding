module

public import SquareFold.TightTurn3R

@[expose] public section
namespace SquareFold.Middle.TightTurnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem case3 : test 3 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.TightTurnScan
