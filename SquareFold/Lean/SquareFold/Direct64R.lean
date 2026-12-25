module

public import SquareFold.DirectScan

@[expose] public section
namespace SquareFold.Middle.Direct

set_option maxHeartbeats 32000000 in
theorem side64R : outer 31 32 31 23 = true := by decide +kernel

end SquareFold.Middle.Direct
