module

public import SquareFold.ReturnSplit
public import SquareFold.Return11Low

@[expose] public section
namespace SquareFold.Middle.ReturnScan

set_option Elab.async false
set_option maxHeartbeats 48000000

private theorem r11_9_23 : row11 9 23 = true := by decide +kernel

private theorem r11_9_24 : row11 9 24 = true := by decide +kernel

private theorem r11_9_25 : row11 9 25 = true := by decide +kernel

private theorem r11_9_26 : row11 9 26 = true := by decide +kernel

private theorem r11_9_27 : row11 9 27 = true := by decide +kernel

private theorem r11_9_28 : row11 9 28 = true := by decide +kernel

private theorem r11_9_29 : row11 9 29 = true := by decide +kernel

theorem r11_9 : Sparse.segment (returns 33) 46 46 46 65 9 9 := by
  refine split11 9
    r11_9_23 r11_9_24 r11_9_25 r11_9_26 r11_9_27 r11_9_28 r11_9_29 ?_
  decide +kernel

end SquareFold.Middle.ReturnScan
