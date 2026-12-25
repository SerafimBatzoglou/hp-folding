module

public import HP3D.StripGuard

/-! Vertical translation of any proved section preserves coverage, disjointness, payments and the turn budget. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def rise (z : ℤ) : Frame := ⟨pt 0 0 z,false⟩

theorem rise_pt (z x y t : ℤ) :
    (rise z).pos (pt x y t) = pt x y (z+t) := by
  apply extCell <;> simp [rise,Frame.pos]

theorem rise_slot (z x t : ℤ) (p : Cell) :
    (rise z).pos p ∈ Bend.slot x (z+t) ↔ p ∈ Bend.slot x t := by
  simp [Bend.slot,rise,Frame.pos]

variable {z x y : ℤ} {A : Finset Site} {n k r : ℕ} {a : Gaps}

theorem rise_bay (z : ℤ) (p : Cell) (h : p ∈ bay x y 0 n) :
    (rise z).pos p ∈ bay x y z n := by
  obtain ⟨i,b,c⟩ := h
  refine ⟨?_,?_,?_⟩
  · simp [side,Frame.pos,rise] at i ⊢
    omega
  · intro j
    rw [b ((rise_slot z x 0 _).mp (by simpa using j)),rise_pt,add_zero]
  have w : z+(n:ℤ)-1=z+(0+n-1) := by omega
  intro j
  rw [w] at j ⊢
  rw [c ((rise_slot ..).mp j),rise_pt]

theorem rise_spine (z : ℤ) (n : ℕ) : spine z n ⊆ (rise z).carry (spine 0 n) := by
  intro u v
  obtain ⟨p,rfl⟩ := spine_site v
  rw [spine_mem] at v
  apply mem_image.mpr
  refine ⟨site (p-pt 0 0 z),spine_mem.mpr ?_,?_⟩
  · simp; omega
  rw [← Frame.coord]
  simp [Frame.pos,rise]

theorem rise_pad (z : ℤ) (n : ℕ) : (rise z).carry (pad 0 n) ⊆ pad z n := by
  intro u v
  obtain ⟨q,h,rfl⟩ := mem_image.mp v
  obtain ⟨p,rfl,_⟩ := wall_site h
  rw [← Frame.coord,pad_mem]
  rw [pad_mem] at h
  simp [Frame.pos,rise]; omega

theorem Extra.riseTo (h : Extra 0 n A) (z : ℤ) : Extra z n ((rise z).carry A) := by
  intro u v
  obtain ⟨q,hq,rfl⟩ := mem_image.mp v
  obtain ⟨p,rfl,b⟩ := h _ hq
  exact ⟨_,Frame.coord _ _,by simp [Frame.pos,rise]; omega⟩

theorem rise_mass (z : ℤ) (n : ℕ) (A : Finset Site) :
    mass 0 n A ≤ mass z n ((rise z).carry A) := by
  have h := links_mono (Subset.refl ((rise z).carry A)) (rise_pad z n)
  rw [Frame.count] at h
  unfold mass
  rw [show Lower.volume ((rise z).carry A) = Lower.volume A from Frame.count ..]
  omega

theorem Section.raiseTo (h : Section a x y 0 n A k r) (z : ℤ)
    (e : spare x y z n) : Section a x y z n ((rise z).carry A) k r := by
  obtain ⟨p,_,q,u,b,d⟩ := h
  have f := d.transform (rise z) (rise_bay z)
  rw [rise_pt,rise_pt,add_zero,show z+(0+(n:ℤ)-1)=z+n-1 by omega] at f
  refine ⟨p,e,q.riseTo z,u,b.trans (Nat.add_le_add_right (rise_mass ..) _),?_⟩
  apply f.mono (Set.Subset.refl _) le_rfl _ _ le_rfl
  · simp only [retained,Frame.carry,image_union]
    exact union_subset_union (rise_spine ..) (Subset.refl _)
  rw [donors,donors,Frame.carry,image_union]
  exact union_subset_union (Subset.refl _) (rise_pad ..)

end

end HP3D.Profile.Runs.Strip
