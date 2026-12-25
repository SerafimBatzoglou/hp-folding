module

public import HP3D.RefinedData05

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part2304 : Valid book 2304 384 := verify (by decide +kernel)

theorem through2688 : Valid book 0 2688 :=
  merge through2304 part2304 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
