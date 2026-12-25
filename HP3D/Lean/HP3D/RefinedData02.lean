module

public import HP3D.RefinedData01

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part768 : Valid book 768 384 := verify (by decide +kernel)

theorem through1152 : Valid book 0 1152 :=
  merge through768 part768 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
