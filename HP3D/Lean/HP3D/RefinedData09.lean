module

public import HP3D.RefinedData08

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part3456 : Valid book 3456 384 := verify (by decide +kernel)

theorem through3840 : Valid book 0 3840 :=
  merge through3456 part3456 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
