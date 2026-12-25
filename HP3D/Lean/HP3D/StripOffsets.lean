module

public import HP3D.StripHits

/-! Shifted masks are actual translations, either by whole levels or into a slightly larger box for representing the padded bar. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour

theorem marked_shift {u : Site} {m n : ℕ} :
    u ∈ marks (m <<< n) ↔ ∃ i, m.testBit i ∧ atSite (i+n)=u := by
  rw [marked]
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨i,⟨a,b⟩,rfl⟩
    exact ⟨_,b,by rw [Nat.sub_add_cancel a]⟩
  rintro ⟨i,b,rfl⟩
  exact ⟨i+n,⟨by omega,by simpa⟩,rfl⟩

theorem levels_shift (m n : ℕ) :
    marks (m <<< (429*n)) = (rise n).carry (marks m) := by
  have e (i : ℕ) : atSite (i+429*n) = (rise n).atSite (atSite i) := by
    unfold atSite
    rw [← Frame.coord]
    apply congrArg site
    apply extCell <;> simp [rise,Frame.pos,point] <;> omega
  ext u
  rw [marked_shift]
  constructor
  · rintro ⟨i,a,rfl⟩
    exact mem_image.mpr ⟨_,at_mark.mpr a,(e i).symm⟩
  intro h
  obtain ⟨v,g,rfl⟩ := mem_image.mp h
  obtain ⟨i,a,rfl⟩ := marked.mp g
  exact ⟨i,a,e i⟩

def raiseFrame : Frame := ⟨pt 0 (-1) 1,false⟩

def offset (m : ℕ) := (m &&& innerGrid) <<< 462

theorem raised (m : ℕ) : marks (offset m) ⊆ raiseFrame.carry (marks m) := by
  intro v h
  obtain ⟨i,a,rfl⟩ := marked_shift.mp h
  rw [Nat.testBit_and,Bool.and_eq_true] at a
  have := grid_bounds a.2
  refine mem_image.mpr ⟨_,at_mark.mpr a.1,?_⟩
  unfold atSite
  rw [← Frame.coord]
  apply congrArg site
  apply extCell <;> simp [raiseFrame,Frame.pos,point] <;> omega

def barMask (n : ℕ) := rails (n+2) ||| (rails (n+2) <<< 33)

theorem bar_inside (n : ℕ) : marks (barMask n) ⊆ raiseFrame.carry (pad 0 n) := by
  intro v h
  rw [barMask,join_marks,rails_marks] at h
  rcases mem_union.mp h with a|b
  · obtain ⟨p,rfl⟩ := spine_site a
    rw [spine_mem] at a
    refine mem_image.mpr ⟨site (p-pt 0 (-1) 1),pad_mem.mpr ?_,?_⟩
    · simp; omega
    rw [← Frame.coord]
    simp [raiseFrame,Frame.pos]
  obtain ⟨i,g,rfl⟩ := marked_shift.mp b
  have t : site (point i) ∈ spine 0 (n+2) := by
    rw [← rails_marks]
    exact at_mark.mpr g
  rw [spine_mem] at t
  refine mem_image.mpr ⟨site (point i-pt 0 0 1),pad_mem.mpr ?_,?_⟩
  · simp; omega
  rw [← Frame.coord,atSite]
  apply congrArg site
  simp only [point,px,py,pz] at t
  apply extCell <;> simp [raiseFrame,Frame.pos,point] <;> omega

end Detour
end

end HP3D.Profile.Runs.Strip
