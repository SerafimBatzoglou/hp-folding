module

public import HP3D.RefinedData11

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part4608 : Valid book 4608 384 := verify (by decide +kernel)

theorem through4992 : Valid book 0 4992 :=
  merge through4608 part4608 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
