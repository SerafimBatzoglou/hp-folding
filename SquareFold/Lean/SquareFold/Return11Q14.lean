module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q13

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_14_23 : row11 14 23 = true := by decide +kernel

private theorem r11_14_24 : row11 14 24 = true := by decide +kernel

private theorem r11_14_25 : row11 14 25 = true := by decide +kernel

private theorem r11_14_26 : row11 14 26 = true := by decide +kernel

private theorem r11_14_27 : row11 14 27 = true := by decide +kernel

private theorem r11_14_28 : row11 14 28 = true := by decide +kernel

private theorem r11_14_29 : row11 14 29 = true := by decide +kernel

theorem r11_14 : Sparse.segment (returns 33) 46 46 46 65 14 14 := by
  refine split11 14
    r11_14_23 r11_14_24 r11_14_25 r11_14_26 r11_14_27 r11_14_28 r11_14_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
