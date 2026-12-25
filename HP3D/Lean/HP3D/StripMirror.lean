module

public import HP3D.StripExtra

/-! Invert the second strip side. The two sides share a top level and can have different bottom levels. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def mirror : Frame := ⟨pt 2 1 0,true⟩
def lo (n : ℕ) : ℤ := 1-n

theorem reflect (p : Cell) : mirror.atSite (site p) = site (pt (2-p 0) (1-p 1) (-p 2)) := by
  rw [← Frame.coord]
  exact congrArg site (extCell (by simp [mirror,Frame.pos])
    (by simp [mirror,Frame.pos]) (by simp [mirror,Frame.pos]))

variable {A B : Finset Site} {n m k : ℕ}

theorem covers (g : m ≤ k) : mirror.carry (pad 0 m) ⊆ pad (lo k) k := by
  intro x h
  obtain ⟨y,a,rfl⟩ := mem_image.mp h
  obtain ⟨p,rfl,_⟩ := wall_site a
  rw [pad_mem] at a
  rw [reflect,pad_mem,px,py,pz]
  unfold lo
  omega

theorem reflected_off (g : Extra 0 m B) (w : ℤ) (t : ℕ) :
    Disjoint (mirror.carry B) (pad w t) := by
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨y,a,rfl⟩ := mem_image.mp u
  obtain ⟨p,rfl,_,_,b,c⟩ := g _ a
  rw [reflect,pad_mem,px,py,pz] at v
  omega

theorem oppose (h : Extra (lo n) n A) (g : Extra 0 m B) :
    Disjoint A (mirror.carry B) := by
  apply disjoint_left.mpr
  intro x u v
  obtain ⟨p,rfl,_,_,a,_⟩ := h x u
  obtain ⟨y,b,e⟩ := mem_image.mp v
  obtain ⟨q,rfl,_,_,c,_⟩ := g _ b
  rw [reflect] at e
  have := congrFun (site_injective e) 1
  rw [py] at this
  omega

def fixed (n m : ℕ) := spine (lo n) n ∪ mirror.carry (spine 0 m)

theorem actual (a : n ≤ k) (b : m ≤ k) : fixed n m ⊆ pad (lo k) k := by
  intro x e
  rcases mem_union.mp e with u|u
  · obtain ⟨p,rfl⟩ := spine_site u
    rw [spine_mem] at u
    rw [pad_mem]
    unfold lo at *
    omega
  apply covers b
  obtain ⟨y,c,rfl⟩ := mem_image.mp u
  obtain ⟨p,rfl⟩ := spine_site c
  exact mem_image.mpr ⟨_,pad_mem.mpr (by rw [spine_mem] at c; omega),rfl⟩

theorem fixed_size (n m : ℕ) : (fixed n m).card = 3*(n+m) := by
  have d : Disjoint (spine (lo n) n) (mirror.carry (spine 0 m)) := by
    apply disjoint_left.mpr
    intro x u v
    obtain ⟨p,rfl⟩ := spine_site u
    obtain ⟨y,b,e⟩ := mem_image.mp v
    obtain ⟨q,rfl⟩ := spine_site b
    rw [spine_mem] at u b
    rw [reflect] at e
    have := congrFun (site_injective e) 1
    rw [py] at this
    omega
  rw [fixed,card_union_of_disjoint d,Frame.carry,card_image_of_injective _ mirror.inject,
    spine_size,spine_size]
  omega

end

end HP3D.Profile.Runs.Strip
