module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Q10

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_11_23 : row11 11 23 = true := by decide +kernel

private theorem r11_11_24 : row11 11 24 = true := by decide +kernel

private theorem r11_11_25 : row11 11 25 = true := by decide +kernel

private theorem r11_11_26 : row11 11 26 = true := by decide +kernel

private theorem r11_11_27 : row11 11 27 = true := by decide +kernel

private theorem r11_11_28 : row11 11 28 = true := by decide +kernel

private theorem r11_11_29 : row11 11 29 = true := by decide +kernel

theorem r11_11 : Sparse.segment (returns 33) 46 46 46 65 11 11 := by
  refine split11 11
    r11_11_23 r11_11_24 r11_11_25 r11_11_26 r11_11_27 r11_11_28 r11_11_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
