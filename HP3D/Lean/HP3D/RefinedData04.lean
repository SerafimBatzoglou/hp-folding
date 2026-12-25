module

public import HP3D.RefinedData03

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part1536 : Valid book 1536 384 := verify (by decide +kernel)

theorem through1920 : Valid book 0 1920 :=
  merge through1536 part1536 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
