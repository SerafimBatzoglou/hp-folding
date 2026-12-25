module

public import HP3D.RefinedData00

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part384 : Valid book 384 384 := verify (by decide +kernel)

theorem through768 : Valid book 0 768 :=
  merge through384 part384 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
