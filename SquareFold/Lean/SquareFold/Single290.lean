module

public import SquareFold.Single290L
public import SquareFold.Single290R

@[expose] public section
namespace SquareFold.Middle.SingleScan

theorem case290 : test 290 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.SingleScan
