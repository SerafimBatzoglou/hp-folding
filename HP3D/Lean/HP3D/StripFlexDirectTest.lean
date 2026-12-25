module

public import HP3D.StripFlexDirect
public import HP3D.StripFlex19Pilot

/-! Check the original block and four corruptions under the primitive verifier. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

namespace Direct.Trial
open W19

set_option maxHeartbeats 90000000
set_option maxRecDepth 100000

def addresses : ℕ := 0xfc000000fa000000f9000000f3000000f2000000f1000000e9000000e8000000e7000000e5000000e4000000e1000000df000000db000000d9000000d7000000d4000000d3000000d1000000cf000000cd000000cc000000cb000000ca000000c9000000c6000000c5000000c4000000c3000000c2000000c1000000bc000000ba000000b9000000b8000000b7000000b4000000b1000000ad000000ac000000a9000000a7000000a4000000a3000000a10000009f0000009b000000990000009800000093000000910000008d0000008c0000008b0000008a00000089000000880000008500000084000000830000008200000081000000780000007700000073000000700000006a000000690000006800000063000000600000005f00000059000000580000005700000051000000500000004f0000004900000048000000460000003900000038000000370000003500000034000000330000002f0000002c0000002a00000027000000260000002500000024000000230000001d0000001b000000180000001400000013000000120000000d0000000c0000000b0000000a000000080000000700000005000000040000000300000000

noncomputable def test (u : ℕ) (s : List ℕ) := verifyShort .nineteen bank 1 111 u s

theorem original : test addresses cmd1 = true := by decide +kernel

/-- Change the first import to the current block. Then in separate tests,
use an absent child, an invalid move label, and a zero encoded fee. -/
theorem damaged :
    (cmd1.headD 0 >>> 79) % 512 = 72 ∧
    test (addresses - addresses%4096 + 4096) cmd1 = false ∧
    test addresses ((cmd1.headD 0 ||| 65535) :: cmd1.tail) = false ∧
    test addresses ((cmd1.headD 0 + (397-72) * 2^79) :: cmd1.tail) = false ∧
    test addresses ((cmd1.headD 0 % 2^88) :: cmd1.tail) = false := by
  decide +kernel

end Direct.Trial

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
