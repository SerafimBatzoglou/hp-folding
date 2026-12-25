module

public import HP3D.SkewBands

/-! The two placements cover opposite levels of the same tilted board. Every designated hole lies on an outer level and costs at most nine incident edges. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section
variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}

def retained (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :=
  (Prism.place w f).carry (pool F w f a)
def lost (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :=
  (Prism.place w f).carry (missing F w f a)

def Fits (w s : ℕ) (F : Fin n → List Bool) := ∀ i, (F i).length+s+20 ≤ 2*w

theorem Fits.side (h : Fits w s F) (e : u ∈ retained F w f a ∪ lost F w f a) :
    u ∈ Board.slab w (2*n) ∧ (if f then 1 ≤ cell u 1 else cell u 1 ≤ 0) := by
  have b : ∃ i, ∃ x ∈ base F w f a i ∪ cut F w f a i,
      (Prism.place w f).atSite x=u := by
    rcases mem_union.mp e with t|t
    · obtain ⟨x,c,rfl⟩ := mem_image.mp t
      obtain ⟨i,_,r⟩ := mem_biUnion.mp c
      exact ⟨i,x,mem_union_left _ r,rfl⟩
    obtain ⟨x,c,rfl⟩ := mem_image.mp t
    obtain ⟨i,_,r⟩ := mem_biUnion.mp c
    exact ⟨i,x,mem_union_right _ r,rfl⟩
  obtain ⟨i,x,q,rfl⟩ := b
  obtain ⟨X,y,rfl,l,r,c,d⟩ := location q
  have := h i
  rw [← Frame.coord,Board.mem,cell_site]
  cases f <;> simp [Prism.place,Frame.pos,foot,diagonal,Depth.heightAt,
    Sweep.level,Prism.sign] <;> omega

theorem outside (d : u ∈ lost F w f a) :
    (FccHP.star u ∩ Board.slab w (2*n)).card ≤ 9 := by
  obtain ⟨v,b,rfl⟩ := mem_image.mp d
  obtain ⟨i,_,y⟩ := mem_biUnion.mp b
  obtain ⟨_,_,_,rfl⟩ := mem_mask.mp y
  rw [← Frame.coord]
  apply Board.outside
  cases f <;> simp [Prism.place,Frame.pos,foot]

theorem cut_apart (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (cut F w f a) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ x y => ne (same (mem_union_right _ x) (mem_union_right _ y))

theorem base_apart (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :
    (↑(univ : Finset (Fin n)) : Set (Fin n)).PairwiseDisjoint (base F w f a) := by
  intro i _ j _ ne
  exact disjoint_left.mpr fun _ x y => ne (same (mem_union_left _ x) (mem_union_left _ y))

end

end HP3D.Profile.Runs.Skew
