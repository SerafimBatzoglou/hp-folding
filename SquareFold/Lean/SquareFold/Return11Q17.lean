module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q16

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_17_23 : row11 17 23 = true := by decide +kernel

private theorem r11_17_24 : row11 17 24 = true := by decide +kernel

private theorem r11_17_25 : row11 17 25 = true := by decide +kernel

private theorem r11_17_26 : row11 17 26 = true := by decide +kernel

private theorem r11_17_27 : row11 17 27 = true := by decide +kernel

private theorem r11_17_28 : row11 17 28 = true := by decide +kernel

private theorem r11_17_29 : row11 17 29 = true := by decide +kernel

theorem r11_17 : Sparse.segment (returns 33) 46 46 46 65 17 17 := by
  refine split11 17
    r11_17_23 r11_17_24 r11_17_25 r11_17_26 r11_17_27 r11_17_28 r11_17_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
