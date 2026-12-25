module

public import HP3D.RefinedData07

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part3072 : Valid book 3072 384 := verify (by decide +kernel)

theorem through3456 : Valid book 0 3456 :=
  merge through3072 part3072 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
