module

public import HP3D.SideSurplus

/-! Final sheet estimate for any bounded field of admissible simultaneous side claims. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

namespace Side
open Way Bond Revision Extension

open Assembly Relay Trade EvenRun Tier
open Run Terminal

variable {f : Field} (h : Admissible f)
include h

theorem local_cost : ∀ᶠ z in bulk, chargeAt z + adjusted f z ≤ budgetAt f z := by
  filter_upwards [budget_old (f:=f),split_cap h,consumed_cap h] with z a b c
  by_cases e : erased z
  · linarith only [a,b e]
  exact c e

theorem improvement (L : Limit) :
    7/2 + L.rate positive + Sample.neutral (Bypass.price L.rate)/2 + mean L f/2 ≤ L.Q := by
  have t := realize_score L (compatible f) (selected_sound h)
    (by filter_upwards [permitted h] with z a u; exact (a u).1)
    (Bypass.extra_fixed.add (adjusted_fixed h)) (by
      filter_upwards [local_cost h] with z e
      rw [← add_assoc]
      exact e)
  rw [add L Bypass.extra_fixed (adjusted_fixed h),adjusted_mean L h] at t
  rw [Bypass.total_eq]
  linarith only [t]


end Side
end Scene
end
end HP3D.Profile
