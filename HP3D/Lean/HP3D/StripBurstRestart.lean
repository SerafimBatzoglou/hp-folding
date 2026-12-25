module

public import HP3D.StripBurstFinish
public import HP3D.StripBurstStore
public import HP3D.StripBurstTariff

/-! The 256 restarts for the two-pass certificate. Only the intervening block checks remain. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Witness
open Burst.Lane

set_option maxRecDepth 60000
set_option maxHeartbeats 60000000

theorem bare : HasBare Data.side := by
  intro p
  refine ⟨(Data.side p)[0]?.getD ⟨0,0,0,0,0,0⟩,?_⟩
  cases p <;> exact ⟨rfl,rfl,rfl⟩

theorem entries : Lane.Run.initialOK bank = true := by decide +kernel

theorem windows : Lane.Run.complete bank := by
  unfold Lane.Run.complete
  decide +kernel

theorem returns : Lane.Run.matchesAll bank 1083 (bank 0) roots = true := by decide +kernel

theorem sufficient (h : Lane.Run.Span Data.side bank 1 1083) : Affine.Paid 3 :=
  Lane.Run.paid Data.book bare entries windows returns h

end Burst.Witness

end Detour.Library
end HP3D.Profile.Runs.Strip
