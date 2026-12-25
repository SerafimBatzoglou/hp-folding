module

public import HP3D.StripIssue

/-! The neighbor pool of a bridge combines both extra masks and just the four bar levels around the join, including virtual end levels. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
namespace Detour

theorem combine_carry (f : Frame) (A B : Finset Site) :
    f.carry (A ∪ B) = f.carry A ∪ f.carry B := image_union _ _

theorem commute (z : ℤ) (A : Finset Site) :
    (rise z).carry (raiseFrame.carry A) = raiseFrame.carry ((rise z).carry A) := by
  have e : (rise z).atSite ∘ raiseFrame.atSite = raiseFrame.atSite ∘ (rise z).atSite := by
    funext a
    simp [rise,raiseFrame,Frame.atSite,add_left_comm]
  simp only [Frame.carry,image_image,e]

theorem rise_wall (z w : ℤ) (n : ℕ) :
    (rise z).carry (pad w n) ⊆ pad (z+w) n := by
  intro u e
  obtain ⟨v,h,rfl⟩ := mem_image.mp e
  obtain ⟨p,rfl,_⟩ := wall_site h
  rw [← Frame.coord,pad_mem]
  rw [pad_mem] at h
  simp [rise,Frame.pos]; omega

namespace Panel

def pool (p q : Panel) :=
  offset p.E ||| (offset q.E <<< (429*p.n)) ||| (barMask 2 <<< (429*(p.n-1)))

def available (p q : Panel) (z : ℤ) :=
  donors (z+p.n-1) 2 (p.more z ∪ q.more (z+p.n))

variable {p q : Panel}

theorem pool_zero (h : 0<p.n) :
    marks (p.pool q) ⊆ raiseFrame.carry (p.available q 0) := by
  rw [pool,join_marks,join_marks,levels_shift,levels_shift,available,zero_add,more,more,
    donors,combine_carry,combine_carry]
  have b : (rise 0).carry (marks p.E) = marks p.E := by
    have t : (rise 0).atSite = id := by funext v; simp [rise,Frame.atSite,site]
    simp [Frame.carry,t]
  rw [b]
  refine union_subset_union (union_subset_union (raised _) ?_) ?_
  · rw [← commute]
    exact image_mono _ (raised _)
  have t := image_mono (f:=(rise (p.n-1:ℕ)).atSite) (bar_inside 2)
  apply Subset.trans t
  rw [← Frame.carry,commute]
  apply image_mono
  simpa only [add_zero,show ((p.n-1:ℕ):ℤ)=(p.n:ℤ)-1 by omega] using
    rise_pad (p.n-1:ℕ) 2

theorem pool_level (h : 0<p.n) (z : ℤ) :
    (rise z).carry (marks (p.pool q)) ⊆ raiseFrame.carry (p.available q z) := by
  apply Subset.trans (show _ ⊆ (rise z).carry (raiseFrame.carry (p.available q 0))
    from image_mono _ (pool_zero h))
  rw [commute]
  apply image_mono
  simp only [available,donors,more,combine_carry,rise_twice,zero_add,add_zero]
  apply union_subset_union (Subset.refl _)
  rw [show z+p.n-1=z+(p.n-1) by omega]
  exact rise_wall ..

end Panel
end Detour
end

end HP3D.Profile.Runs.Strip
