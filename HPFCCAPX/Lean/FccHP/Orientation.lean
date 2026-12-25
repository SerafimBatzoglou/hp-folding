module

public import FccHP.Departure

/-! Around a marker the two neighboring valleys lie on opposite faces.
The slope before and after the marker agrees. -/
@[expose] public section
namespace FccHP.Fold

variable {w : Word} {f : Fold w} {N k : ℕ} {x d v p q : Site} {l u : ℤ → ℤ}
  {z t : ℤ}

def Deep (N : ℕ) (z : ℤ) := -(N : ℤ)+4 < z ∧ z < (N : ℤ)-4

namespace Strip
variable (a : f.Strip x d v p q N k l u)

include a in
theorem nearby_thin (len : 400 ≤ k) (m : Deep N z) (h : Marker l u z)
    (near : z-2 ≤ t ∧ t ≤ z+2) (ne : t ≠ z) : u t = l t+1 := by
  unfold Deep at m
  have mt : InRows N t := by unfold InRows; omega
  have mz : InRows N z := by unfold InRows; omega
  apply (a.thickness mt).resolve_right
  intro bad
  rcases lt_or_gt_of_ne ne with e|e
  · have := a.spacing mt mz bad h e
    omega
  · have := a.spacing mz mt h bad e
    omega

theorem left_valley (len : 400 ≤ k) (m : Deep N z) (h : Marker l u z) :
    (u (z-1) = u (z-2) ∧ a.slab.bottom.Valley (z-1)) ∨
    (u (z-1) = u (z-2)-1 ∧ a.slab.top.Valley (z-1)) := by
  have b := a.nearby_thin (t := z-2) len m h (by omega) (by omega)
  have c := a.nearby_thin (t := z-1) len m h (by omega) (by omega)
  have l' := a.slab.low (z-1)
  have s := a.slab.high (z-1)
  have t' := a.slab.high (z-2)
  rw [sub_add_cancel] at s l'
  rw [show z-2+1 = z-1 by omega] at t'
  unfold Marker at h
  simp only [Panel.Valley,Slab.top,Slab.bottom,sub_add_cancel,show z-1-1 = z-2 by omega]
  omega

theorem right_valley (len : 400 ≤ k) (m : Deep N z) (h : Marker l u z) :
    (u (z+2) = u (z+1) ∧ a.slab.top.Valley (z+1)) ∨
    (u (z+2) = u (z+1)-1 ∧ a.slab.bottom.Valley (z+1)) := by
  have b := a.nearby_thin (t := z+2) len m h (by omega) (by omega)
  have c := a.nearby_thin (t := z+1) len m h (by omega) (by omega)
  have l' := a.slab.low z
  have s := a.slab.high z
  have t' := a.slab.high (z+1)
  rw [show z+1+1 = z+2 by omega] at t'
  unfold Marker at h
  simp only [Panel.Valley,Slab.top,Slab.bottom,add_sub_cancel_right,show z+1+1 = z+2 by omega]
  omega

/-- The first case has rising physical height on either side. The
second case has falling physical height on either side. -/
theorem orientation (len : 400 ≤ k) (m : Deep N z) (h : Marker l u z) :
    (u (z-1) = u (z-2) ∧ u (z+2) = u (z+1) ∧
      a.slab.bottom.Valley (z-1) ∧ a.slab.top.Valley (z+1)) ∨
    (u (z-1) = u (z-2)-1 ∧ u (z+2) = u (z+1)-1 ∧
      a.slab.top.Valley (z-1) ∧ a.slab.bottom.Valley (z+1)) := by
  have wide := a.wide
  obtain ⟨top,bottom⟩ := a.peaks (z := z) (by unfold Deep at m; omega) h
  have pad : -(N : ℤ)+1 < z ∧ z < (N : ℤ)-1 := by unfold Deep at m; omega
  rcases a.left_valley len m h with ⟨l1,l2⟩|⟨l1,l2⟩ <;>
    rcases a.right_valley len m h with ⟨r1,r2⟩|⟨r1,r2⟩
  · exact .inl ⟨l1,r1,l2,r2⟩
  · exact (a.slab.bottom.no_three (k := k) a.good (by omega) (by omega)
      pad (.inl bottom) (.inr l2) (.inr r2)).elim
  · exact (a.slab.top.no_three (k := k) a.good (by omega) (by omega)
      pad (.inl top) (.inr l2) (.inr r2)).elim
  · exact .inr ⟨l1,r1,l2,r2⟩

end Strip
end FccHP.Fold
