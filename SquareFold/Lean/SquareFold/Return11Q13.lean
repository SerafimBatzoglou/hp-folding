module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q12

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_13_23 : row11 13 23 = true := by decide +kernel

private theorem r11_13_24 : row11 13 24 = true := by decide +kernel

private theorem r11_13_25 : row11 13 25 = true := by decide +kernel

private theorem r11_13_26 : row11 13 26 = true := by decide +kernel

private theorem r11_13_27 : row11 13 27 = true := by decide +kernel

private theorem r11_13_28 : row11 13 28 = true := by decide +kernel

private theorem r11_13_29 : row11 13 29 = true := by decide +kernel

theorem r11_13 : Sparse.segment (returns 33) 46 46 46 65 13 13 := by
  refine split11 13
    r11_13_23 r11_13_24 r11_13_25 r11_13_26 r11_13_27 r11_13_28 r11_13_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
