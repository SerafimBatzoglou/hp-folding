module

public import HP3D.SkewFace

/-! Exact cardinals and disjointness of both sets after the physical translation and inversion. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

variable {n s W w : ℕ} {f : Bool} {F G : Fin n → List Bool} {a : Fin n → Fin s}
  {p δ : ℝ} {i : Fin n} {u : Site}

def size (F : Fin n → List Bool) := ∑ i, (F i).length
def cost (F : Fin n → List Bool) := ∑ i, holes (F i)
def paid (F : Fin n → List Bool) := ∑ i, pairs (F i)

theorem distinct : Disjoint (lost F w f a) (retained F w f a) := by
  apply disjoint_left.mpr
  intro y e d
  obtain ⟨z,t,rfl⟩ := mem_image.mp e
  obtain ⟨x,r,v⟩ := mem_image.mp d
  obtain rfl := (Prism.place w f).inject v
  obtain ⟨i,_,g⟩ := mem_biUnion.mp t
  obtain ⟨j,_,y⟩ := mem_biUnion.mp r
  obtain rfl := same (mem_union_right _ g) (mem_union_left _ y)
  exact disjoint_left.mp disjoint g y

theorem counts_lost (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :
    (lost F w f a).card=cost F := by
  rw [lost,Frame.carry,card_image_of_injective _ (Frame.inject _),missing,
    card_biUnion (cut_apart ..)]
  exact sum_congr rfl fun i _ => mask_count ..

theorem counts_retained (F : Fin n → List Bool) (w : ℕ) (f : Bool) (a : Fin n → Fin s) :
    (retained F w f a).card + cost F = 2*size F := by
  rw [retained,Frame.carry,card_image_of_injective _ (Frame.inject _),pool,
    card_biUnion (base_apart ..),cost,← sum_add_distrib,size,mul_sum]
  exact sum_congr rfl fun i _ => occupancy ..

variable {b : Fin n → Fin s}

theorem separate (h : Fits w s F) (g : Fits w s G) :
    Disjoint (retained F w false a ∪ lost F w false a)
      (retained G w true b ∪ lost G w true b) := by
  apply disjoint_left.mpr
  intro x v u
  have m : cell x 1 ≤ 0 := (h.side v).2
  have r : 1 ≤ cell x 1 := (g.side u).2
  omega

end

end HP3D.Profile.Runs.Skew
