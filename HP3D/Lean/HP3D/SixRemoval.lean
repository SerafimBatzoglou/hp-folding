module

public import HP3D.SixPool

/-! Deletion in an arbitrary finite FCC board. Every outer cut saves three units compared to the twelve-edge charge and every deleted-deleted edge is returned. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {B C D S : Finset Site}

theorem cost (c : C ⊆ D)
    (top : ∀ x ∈ C, (FccHP.star x ∩ S).card ≤ 9) :
    links D S + 3*C.card ≤ 12*D.card := by
  have z (x : Site) : (FccHP.star x ∩ S).card ≤ 12 := by
    apply (card_le_card inter_subset_left).trans
    rw [FccHP.star]
    exact card_image_le.trans (by decide +kernel)
  have r : ∑ x ∈ D, (if x ∈ C then 3 else 0) = 3*C.card := by
    rw [← sum_filter,show D.filter (· ∈ C)=C by ext; simp; exact fun h => c h]
    simp [mul_comm]
  rw [← r,links,← sum_add_distrib]
  calc
    _ ≤ ∑ _x ∈ D, 12 := by
      apply sum_le_sum
      intro x _
      split
      · have := top x (by assumption)
        omega
      simpa using z x
    _ = _ := by simp [mul_comm]

theorem deletion (b : B ⊆ S) (d : D ⊆ S \ B) (c : C ⊆ D)
    (top : ∀ x ∈ C, (FccHP.star x ∩ S).card ≤ 9) :
    volume S + volume D + 6*C.card + 24*B.card ≤ volume B + 24*S.card := by
  let X := S \ B
  have r : X ∪ B = S := sdiff_union_of_subset b
  have e : Disjoint X B := sdiff_disjoint
  have v := volume_union e
  rw [r] at v
  have y := links_union e X
  rw [r,links_comm S X,links_comm B X] at y
  change links X S = volume X + links X B at y
  have k := card_union_of_disjoint e
  rw [r] at k
  have g : volume D ≤ volume X := volume_mono d
  have q := cost (S:=S) (D:=X) (c.trans d) top
  omega

end Missing
end

end Tiles

end HP3D.Profile.Runs
