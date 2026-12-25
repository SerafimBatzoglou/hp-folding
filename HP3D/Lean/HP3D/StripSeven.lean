module

public import HP3D.StripSixProof

/-! Remove both SIX estimates from the list of open strip certificates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

def seven : Finset ℕ := {3,5,6,7,19,20,35}

theorem remaining (w : ∀ i ∈ seven, Affine.Paid i) : ∀ i ∈ Affine.ids, Affine.Paid i := by
  intro i h
  rw [show Affine.ids=insert 36 (insert 37 seven) by decide +kernel] at h
  simp only [mem_insert] at h
  rcases h with rfl | rfl | h
  · exact Six.paid.1
  · exact Six.paid.2
  exact w i h

theorem after_six (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ seven, Affine.Paid i) (r : Compact.Regional selected)
    (c : Compact.Comparison Compact.offers) : ThreeQuarters :=
  via_prefixes s p (remaining w) r c

end Detour.Library

end HP3D.Profile.Runs.Strip
