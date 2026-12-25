module

public import SquareFold.Arc5L
public import SquareFold.Arc5R

@[expose] public section
namespace SquareFold.Middle.ArcScan

theorem case5 : test 5 = true := Bool.and_eq_true_iff.mpr ⟨left,right⟩

end SquareFold.Middle.ArcScan
