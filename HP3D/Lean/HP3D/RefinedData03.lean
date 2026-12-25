module

public import HP3D.RefinedData02

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part1152 : Valid book 1152 384 := verify (by decide +kernel)

theorem through1536 : Valid book 0 1536 :=
  merge through1152 part1152 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
