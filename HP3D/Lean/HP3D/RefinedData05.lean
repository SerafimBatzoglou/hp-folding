module

public import HP3D.RefinedData04

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part1920 : Valid book 1920 384 := verify (by decide +kernel)

theorem through2304 : Valid book 0 2304 :=
  merge through1920 part1920 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
