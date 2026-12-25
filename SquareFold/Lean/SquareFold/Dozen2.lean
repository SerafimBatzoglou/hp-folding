module

public import SquareFold.Dozen2L

@[expose] public section
namespace SquareFold.Middle.DozenScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem case2 : test 2 = true := Bool.and_eq_true_iff.mpr ⟨equal,equal⟩

end SquareFold.Middle.DozenScan
