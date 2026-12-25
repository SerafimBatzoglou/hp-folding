module

public import CubicHP.TrackCompact

/-! Separate the two remaining unbounded patterns by their tags.
All fixed tiles now have at most four complete edited intervals. -/
@[expose] public section
namespace CubicHP.Ratio
open Cost
noncomputable section

namespace Frontier.Interval.Edit

def LongRoutes := CoreRoutes Job.Long
def CompactRoutes := CoreRoutes Job.Compact

theorem test_long : CanTest Job.Long := by
  intro U x w a z i t v o b l n
  exact (test_code 2 i t v o b l n).or (test_code 3 i t v o b l n)

theorem families (a : LongRoutes) (b : CompactRoutes) : MultiRoutes := by
  apply CoreRoutes.partition (P := Job.Long) (A := fun d => ¬d.Lead) test_long a
  intro t v
  obtain ⟨f,p,c⟩ := b t v
  refine ⟨f,p,?_⟩
  intro w o u i j d h e
  exact c w o u i j h (h.compact e.1 e.2)

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem route_families_suffice (a : LongRoutes) (b : CompactRoutes) : Target :=
  multi_routes_suffice (families a b)

end
end CubicHP.Ratio
