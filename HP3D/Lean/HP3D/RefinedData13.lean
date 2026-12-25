module

public import HP3D.RefinedData12

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part4992 : Valid book 4992 384 := verify (by decide +kernel)

theorem through5376 : Valid book 0 5376 :=
  merge through4992 part4992 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
