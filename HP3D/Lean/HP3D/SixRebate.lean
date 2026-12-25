module

public import HP3D.SixShadow

/-! Two distinct edges at every mark, and the whole same-row rebate in geometric contact units. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

theorem diagonal (z x : ℤ) : Adj (loc z true x) (loc z false x) ∧
    Adj (loc z true x) (loc z false (x-1)) := by
  constructor <;> apply (step_delta _ _).mpr <;>
    simp only [px,py,pz,sub_right_comm,sub_self,zero_sub] <;> decide +kernel

theorem two {l : List Chunk} {f : Bool} (p : Planned l f) (d : noLeft l) (b z : ℤ) :
    2*tally marks l ≤ links (layer l b z true) (layer l b z false) := by
  have t : (layer l b z true).card=tally marks l := by
    rw [layer,card_image_of_injective _ (same _ _),MaskRows.card]
    rfl
  calc
    _ = ∑ _a ∈ layer l b z true, 2 := by simp [t,mul_comm]
    _ ≤ _ := by
      apply sum_le_sum
      intro a e
      obtain ⟨x,h,rfl⟩ := exists_loc e
      obtain ⟨u,v⟩ := shadow p d h
      have g := diagonal z x
      have n : loc z false x ≠ loc z false (x-1) :=
        fun r => by have := (loc_eq r).1; omega
      have eq : ({loc z false x,loc z false (x-1)} : Finset Site).card=2 := by simp [n]
      rw [← eq]
      exact card_le_card (insert_subset (mem_inter.mpr ⟨mem_star.mpr g.1,layer_at u⟩)
        (singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_star.mpr g.2,layer_at v⟩)))

theorem rebate {l : Line} (h : Done l) (b z : ℤ) :
    2*refund l.chunks ≤ volume (holes l.chunks b z) := by
  have t := flat l.chunks b z
  have k := two h.2.1 h.2.2.1 b z
  rw [holes,volume_union (separate ..),links_comm]
  unfold refund
  omega

end Missing
end

end Tiles

end HP3D.Profile.Runs
