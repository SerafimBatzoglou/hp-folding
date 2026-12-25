module

public import HP3D.RefinedData13

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part5376 : Valid book 5376 16 := verify (by decide +kernel)

theorem through5392 : Valid book 0 5392 :=
  merge through5376 part5376 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
