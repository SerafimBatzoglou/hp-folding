module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q9

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_10_23 : row11 10 23 = true := by decide +kernel

private theorem r11_10_24 : row11 10 24 = true := by decide +kernel

private theorem r11_10_25 : row11 10 25 = true := by decide +kernel

private theorem r11_10_26 : row11 10 26 = true := by decide +kernel

private theorem r11_10_27 : row11 10 27 = true := by decide +kernel

private theorem r11_10_28 : row11 10 28 = true := by decide +kernel

private theorem r11_10_29 : row11 10 29 = true := by decide +kernel

theorem r11_10 : Sparse.segment (returns 33) 46 46 46 65 10 10 := by
  refine split11 10
    r11_10_23 r11_10_24 r11_10_25 r11_10_26 r11_10_27 r11_10_28 r11_10_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
