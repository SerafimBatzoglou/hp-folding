module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q11

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_12_23 : row11 12 23 = true := by decide +kernel

private theorem r11_12_24 : row11 12 24 = true := by decide +kernel

private theorem r11_12_25 : row11 12 25 = true := by decide +kernel

private theorem r11_12_26 : row11 12 26 = true := by decide +kernel

private theorem r11_12_27 : row11 12 27 = true := by decide +kernel

private theorem r11_12_28 : row11 12 28 = true := by decide +kernel

private theorem r11_12_29 : row11 12 29 = true := by decide +kernel

theorem r11_12 : Sparse.segment (returns 33) 46 46 46 65 12 12 := by
  refine split11 12
    r11_12_23 r11_12_24 r11_12_25 r11_12_26 r11_12_27 r11_12_28 r11_12_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
