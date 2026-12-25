module

public import HP3D.SixKept

/-! Every claimed deleted site lies in the original row slab and is absent from the retained sites. Outer cuts lie at depth two. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {w : Site} {b z : ℤ} {c : Chunk} {l : Line} {f : Bool}

theorem layer_loc {s : List Chunk} (h : w ∈ layer s b z f) :
    InRow b z (tally Chunk.n s) w ∧ cell w 1=depth f := by
  obtain ⟨x,d,rfl⟩ := exists_loc h
  obtain ⟨p,q⟩ := MaskRows.inside d
  simp only [InRow,loc,cell_site,px,py,pz]
  cases f <;> simp [depth,p,q]

theorem hole_loc (h : w ∈ holes l.chunks b z) : InRow b z l.len w := by
  rw [Line.length]
  rcases mem_union.mp h with h|h <;> exact (layer_loc h).1

theorem one_absent (c : Chunk) (b z : ℤ) (f : Bool) :
    Disjoint (layer [c] b z f) (c.sites b z) := by
  apply disjoint_left.mpr
  intro _ g h
  obtain ⟨x,m,rfl⟩ := exists_loc g
  rw [mask,mask,union_empty,at_one] at m
  obtain ⟨_,_,_,_,_,u,v⟩ := c.bounds (c.member.mp h)
  have a (e : c.markL=true) : c.cutL=true := (Tiles.both (marked_left e)).1
  have r (e : c.markR=true) : c.cutR=true := (Tiles.both (marked_right e)).2
  simp only [px,py,Chunk.first,Chunk.last,Chunk.l,Chunk.r] at u v
  rcases m with ⟨rfl,d⟩|⟨rfl,d⟩
  · specialize u rfl
    cases f
    · change c.cutL=true at d
      simp [d,depth] at u; omega
    change c.markL=true at d
    simp [d,a d,depth] at u
  specialize v rfl
  cases f
  · change c.cutR=true at d
    simp [d,depth] at v; omega
  change c.markR=true at d
  simp [d,r d,depth] at v

theorem absent (l : Line) (b z : ℤ) (f : Bool) :
    Disjoint (layer l.chunks b z f) (Line.kept b z l) := by
  induction l generalizing b with
  | last c => exact one_absent c b z f
  | cons c a l ih =>
    rw [Line.chunks,(split_layer ..).1,Line.kept]
    apply disjoint_left.mpr
    intro w g h
    rcases mem_union.mp g with p|p <;> rcases mem_union.mp h with q|q
    · exact disjoint_left.mp (one_absent ..) p q
    · have x := (layer_loc p).1.2.2.2.1
      simp [tally] at x
      have := (kept_loc q).2.2.1
      omega
    · exact (not_lt.mpr (layer_loc p).1.2.2.1) (chunk_loc q).2.2.2.1
    exact disjoint_left.mp (ih _) p q

theorem deleted_row (l : Line) (b z : ℤ) :
    Disjoint (holes l.chunks b z) (Line.kept b z l) :=
  Finset.disjoint_union_left.mpr ⟨absent ..,absent ..⟩

end Missing
end

end Tiles

end HP3D.Profile.Runs
