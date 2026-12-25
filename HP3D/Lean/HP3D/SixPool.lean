module

public import HP3D.SixExcluded

/-! Face totals. The retained sites are disjoint from the claimed deleted sites. The latter include all the outer cuts. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {ι : Type} [Fintype ι] {t : Sample} {s : ℕ}

def roof (F : FaceRows ι t) (a : ι → Fin s) :=
  univ.biUnion fun i => layer (F.panel i).line.chunks (a i).val (F.level i) false

def sumOf (F : FaceRows ι t) (f : Chunk → ℕ) := ∑ i, tally f (F.panel i).line.chunks
def charges (F : FaceRows ι t) := ∑ i, removal (F.panel i).line.chunks

variable (F : FaceRows ι t) (a : ι → Fin s)

theorem pool_size : sumOf F Chunk.m ≤ (F.pool a).card := by
  rw [FaceRows.pool,card_biUnion (Missing.disjoint _ F.separate ?_)]
  · exact sum_le_sum fun _ _ => kept_size _ _ _
  intro i w h
  have m := kept_loc h
  rw [← m.1,site_height,m.2.1]

theorem roof_size : (roof F a).card = sumOf F cuts := by
  rw [roof,card_biUnion (Missing.disjoint _ F.separate ?_)]
  · apply sum_congr rfl
    intro i _
    rw [layer,card_image_of_injective _ (same ..),MaskRows.card]
    rfl
  intro i w h
  have m := (layer_loc h).1
  rw [← m.1,site_height,m.2.1]

theorem roof_sub : roof F a ⊆ deleted F a := by
  intro w h
  obtain ⟨i,e,d⟩ := mem_biUnion.mp h
  exact mem_biUnion.mpr ⟨i,e,mem_union_left _ d⟩

theorem pool_clear (e : ∀ i, (F.panel i).x=0) :
    Disjoint (deleted F a) (F.pool a) := by
  apply disjoint_left.mpr
  intro w h d
  obtain ⟨i,_,g⟩ := mem_biUnion.mp h
  obtain ⟨j,_,r⟩ := mem_biUnion.mp d
  have y := (kept_loc r).2.1
  have x := (hole_loc g).2.1
  obtain rfl := F.separate (x.symm.trans y)
  rw [Panel.left,e,zero_add] at r
  exact disjoint_left.mp (deleted_row ..) g r

theorem face_count : 3*MaskRows.size F = sumOf F Chunk.m + sumOf F cuts + sumOf F special := by
  unfold MaskRows.size sumOf
  rw [mul_sum,← sum_add_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by rw [Line.length,occupancy]

theorem face_cost : charges F = 9*sumOf F cuts + 12*sumOf F special := by
  simp only [charges,removal,sumOf,mul_sum,sum_add_distrib]

theorem cost_bound :
    36*MaskRows.size F ≤ 12*(F.pool a).card + 3*(roof F a).card + charges F := by
  rw [face_cost,roof_size]
  have := face_count F
  have := pool_size F a
  omega

end Missing
end

end Tiles

end HP3D.Profile.Runs
