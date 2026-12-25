module

public import SquareFold.Triangle10R

@[expose] public section
namespace SquareFold.Middle.TriangleScan

set_option Elab.async false
set_option maxHeartbeats 48000000

theorem case10 : test 10 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.TriangleScan
