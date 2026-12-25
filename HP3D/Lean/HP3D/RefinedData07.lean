module

public import HP3D.RefinedData06

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part2688 : Valid book 2688 384 := verify (by decide +kernel)

theorem through3072 : Valid book 0 3072 :=
  merge through2688 part2688 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
