module

public import HP3D.DepthPlan

/-! Outer joins may drop two levels at the boundary after an extra H. Use a diagonal pair of rays for the first part, leaving a final vertical step. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


open Returns.Face

theorem diagonal (x y z : ℤ) :
    Both (pt x (y+1) z) (pt (x+1) y z) (roof x (x+1) (y+1) y z) := by
  have a : Step (pt x (y+1) z) (pt (x+1) y z) := by simp [step_delta]; decide
  have b : Step (pt x (y+1) z) (pt (x+1) y z + pt 0 1 0) := by simp [step_delta]; decide
  apply (parallel a vertical_dir (.inr b) 0 (by simp) rfl).mono
  rintro w (rfl|rfl|⟨m,rfl⟩|⟨m,rfl⟩)
  · exact .inl ⟨rfl,le_rfl,rfl⟩
  · exact .inr ⟨rfl,le_rfl,rfl⟩
  · left; simp [ray,top]; omega
  right; simp [ray,top]; omega

theorem contour2 (x z p q : ℤ) (d : p-2 ≤ q ∧ q ≤ p+1) (n : ℕ) (h : 2 ≤ n) :
    Wire (roof x (x+1) p q z) (pt x p z) (pt (x+1) q z) n 6 := by
  by_cases e : p-1 ≤ q
  · exact contour _ _ _ _ ⟨e,d.2⟩ _ h
  have y : p=q+1+1 := by omega
  subst p
  have u := wiring (diagonal x (q+1) z).2 (show 0 < n-1 by omega)
  have t := tack u (Returns.Face.vertical (x+1) q z) (by simp [roof,top])
  rw [show 1+(n-1)=n by omega] at t
  apply (flip t).mono _ le_rfl
  rintro w (rfl|l|r)
  · exact .inr ⟨rfl,le_rfl,rfl⟩
  · exact .inl l
  exact .inr ⟨r.1,by have := r.2.1; omega,r.2.2⟩

namespace Block
variable {k : ℕ}

def first (b : Block k) : ℤ := b.toChoice.high k 0 - (1:ℤ)
def last (b : Block k) : ℤ := b.toChoice.high k (b.n-1) - (1:ℤ)

theorem ends (b : Block k) :
    (k:ℤ)-2 ≤ b.first ∧ b.first ≤ (k:ℤ)-1 ∧ (k:ℤ)-2 ≤ b.last ∧ b.last ≤ k := by
  have u := b.ok.wide
  have d := b.ok.depth
  have r := b.ok.bounds (b.n-1) (by omega)
  unfold first last
  unfold Choice.high at *
  split_ifs at * <;> omega

theorem join (b c : Block k) (x z : ℤ) (n : ℕ) (h : 2 ≤ n) :
    Wire (roof x (x+1) b.last c.first z)
      (pt x b.last z) (pt (x+1) c.first z) n 6 := by
  have := b.ends
  have := c.ends
  exact contour2 _ _ _ _ (by omega) _ h

end Block

end HP3D.Profile.Runs.Depth
