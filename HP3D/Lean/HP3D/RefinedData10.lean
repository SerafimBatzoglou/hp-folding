module

public import HP3D.RefinedData09

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part3840 : Valid book 3840 384 := verify (by decide +kernel)

theorem through4224 : Valid book 0 4224 :=
  merge through3840 part3840 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
