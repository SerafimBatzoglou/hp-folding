module

public import HP3D.RefinedData10

/-! REFINED instructions proposed by Lean/tools/strip_refined.py. Kernel checks on actual catalogue entries. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Refined

set_option maxRecDepth 24000
set_option maxHeartbeats 10000000

theorem part4224 : Valid book 4224 384 := verify (by decide +kernel)

theorem through4608 : Valid book 0 4608 :=
  merge through4224 part4224 rfl

end HP3D.Profile.Runs.Strip.Detour.Library.Refined
