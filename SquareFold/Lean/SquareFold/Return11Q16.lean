module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q15

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_16_23 : row11 16 23 = true := by decide +kernel

private theorem r11_16_24 : row11 16 24 = true := by decide +kernel

private theorem r11_16_25 : row11 16 25 = true := by decide +kernel

private theorem r11_16_26 : row11 16 26 = true := by decide +kernel

private theorem r11_16_27 : row11 16 27 = true := by decide +kernel

private theorem r11_16_28 : row11 16 28 = true := by decide +kernel

private theorem r11_16_29 : row11 16 29 = true := by decide +kernel

theorem r11_16 : Sparse.segment (returns 33) 46 46 46 65 16 16 := by
  refine split11 16
    r11_16_23 r11_16_24 r11_16_25 r11_16_26 r11_16_27 r11_16_28 r11_16_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
