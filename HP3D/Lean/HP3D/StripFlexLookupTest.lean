module

public import HP3D.StripFlexLookup
public import HP3D.StripFlexDirectTest

/-! Replay the original and corrupted packets with the new evaluator. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.Trial
open W19
open Direct.Trial (addresses)
set_option maxHeartbeats 90000000
set_option maxRecDepth 100000

noncomputable def sample (u : ℕ) (s : List ℕ) := verify .nineteen bank 1 111 u s

theorem original : sample addresses cmd1 = true := by decide +kernel

theorem damaged :
    sample (addresses - addresses%4096 + 4096) cmd1 = false ∧
    sample addresses ((cmd1.headD 0 ||| 65535) :: cmd1.tail) = false ∧
    sample addresses ((cmd1.headD 0 + (397-72) * 2^79) :: cmd1.tail) = false ∧
    sample addresses ((cmd1.headD 0 % 2^88) :: cmd1.tail) = false := by
  decide +kernel

end HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed.Lookup.Trial
