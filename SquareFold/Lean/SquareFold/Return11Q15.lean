module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q14

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_15_23 : row11 15 23 = true := by decide +kernel

private theorem r11_15_24 : row11 15 24 = true := by decide +kernel

private theorem r11_15_25 : row11 15 25 = true := by decide +kernel

private theorem r11_15_26 : row11 15 26 = true := by decide +kernel

private theorem r11_15_27 : row11 15 27 = true := by decide +kernel

private theorem r11_15_28 : row11 15 28 = true := by decide +kernel

private theorem r11_15_29 : row11 15 29 = true := by decide +kernel

theorem r11_15 : Sparse.segment (returns 33) 46 46 46 65 15 15 := by
  refine split11 15
    r11_15_23 r11_15_24 r11_15_25 r11_15_26 r11_15_27 r11_15_28 r11_15_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
