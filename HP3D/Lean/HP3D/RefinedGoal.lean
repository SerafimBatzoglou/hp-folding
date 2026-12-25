module

public import HP3D.RefinedProof
public import HP3D.StripSeven

/-! Remaining strip and circulation hypotheses after verifying all three late strip offers. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour.Library

def pending : Finset ℕ := {3,5,6,7,19,20}

theorem late (L : Limit) : L.Achieves 35 ∧ L.Achieves 36 ∧ L.Achieves 37 := by
  have earn {i : ℕ} (hi : i ∈ Affine.ids) (e : Affine.Paid i) : L.Achieves i := by
    obtain ⟨d,r⟩ := Affine.represents L hi
    rw [Limit.Achieves,← r]
    exact Affine.Invoice.physical d e L
  exact ⟨earn (by decide) Refined.paid,earn (by decide) Six.paid.1,
    earn (by decide) Six.paid.2⟩

theorem after_refined (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Compact.Regional selected)
    (c : Compact.Comparison Compact.offers) : ThreeQuarters := by
  apply after_six s p _ r c
  intro i h
  rw [show seven=insert 35 pending by decide +kernel] at h
  rcases mem_insert.mp h with rfl|h
  · exact Refined.paid
  exact w i h

end Detour.Library

end HP3D.Profile.Runs.Strip
