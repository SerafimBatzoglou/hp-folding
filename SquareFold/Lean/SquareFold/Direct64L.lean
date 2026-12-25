module

public import SquareFold.DirectScan

@[expose] public section
namespace SquareFold.Middle.Direct

set_option maxHeartbeats 32000000 in
theorem side64L : outer 31 31 32 23 = true := by decide +kernel

end SquareFold.Middle.Direct
