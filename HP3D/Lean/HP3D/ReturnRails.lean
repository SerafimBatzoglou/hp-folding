module

public import HP3D.ReturnReserve

/-! Normalized FCC rails. A fixed pair of parallel rays can carry a prescribed number of beads in either direction. -/
@[expose] public section
namespace HP3D.Profile.Runs.Returns
open Finset Filter Topology
open scoped Classical


namespace Face
open Grid Lower FccHP

def top (x y z : ℤ) : Set Cell := {p | p 0 = x ∧ y ≤ p 1 ∧ p 2 = z}
def roof (x u p q z : ℤ) := top x p z ∪ top u q z

theorem vertical (x y z : ℤ) : Step (pt x y z) (pt x (y+1) z) := by
  simp [step_delta]; decide

theorem across (x y z : ℤ) : Step (pt x y z) (pt (x+1) y z) := by
  simp [step_delta]; decide

theorem along (x y z : ℤ) : Step (pt x y z) (pt x y (z+1)) := by
  simp [step_delta]; decide

theorem vertical_dir : Step 0 (pt 0 1 0) := by unfold Step Adj; decide

theorem wiring {x y : Cell} {s : Set Cell} (h : Routes x y s)
    {n : ℕ} (a : 0 < n) : Wire s x y n 5 := by
  obtain ⟨v,t,i,g,_⟩ := h (n-1)
  rw [show Lower.span [n-1] = n by simp [Lower.span,body]; omega] at t i g
  exact ⟨v,t,i,g⟩

theorem across_rails (x y z : ℤ) :
    Both (pt x y z) (pt (x+1) y z) (roof x (x+1) y y z) := by
  have d : Step (pt x y z + pt 0 1 0) (pt (x+1) y z) := by
    simp [step_delta]; decide
  apply (parallel (across x y z) vertical_dir (.inl d) 0 (by simp) rfl).mono
  rintro w (rfl|rfl|⟨m,rfl⟩|⟨m,rfl⟩)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  · exact .inr ⟨rfl,le_rfl,rfl⟩
  · left; simp [ray,top]; omega
  right; simp [ray,top]; omega

theorem along_rails (x y z : ℤ) :
    Both (pt x y z) (pt x y (z+1)) (top x y z ∪ top x y (z+1)) := by
  have d : Step (pt x y z + pt 0 1 0) (pt x y (z+1)) := by
    simp [step_delta]; decide
  apply (parallel (along x y z) vertical_dir (.inl d) 2 (by simp) rfl).mono
  rintro w (rfl|rfl|⟨m,rfl⟩|⟨m,rfl⟩)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  · exact .inr ⟨rfl,le_rfl,rfl⟩
  · left; simp [ray,top]; omega
  right; simp [ray,top]; omega

end Face

end HP3D.Profile.Runs.Returns
