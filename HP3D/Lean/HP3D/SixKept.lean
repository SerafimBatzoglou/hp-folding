module

public import HP3D.SixDeleted

/-! Every retained H occupies a distinct site of its assigned chunk. Bound the full row footprint and sum the retained cardinalities. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

def InRow (b z : ℤ) (n : ℕ) (w : Site) :=
  site (cell w)=w ∧ cell w 2=z ∧ b ≤ cell w 0 ∧ cell w 0 < b+n ∧
    0 ≤ cell w 1 ∧ cell w 1 ≤ 2

variable {w : Site} {b z : ℤ} {c : Chunk} {l : Line}

theorem chunk_loc (h : w ∈ c.sites b z) : InRow b z c.n w := by
  obtain ⟨d,e⟩ := Tube.witness (c.placed b z) h
  obtain ⟨a,f,g,i,j,_⟩ := c.bounds d
  exact ⟨e,a,f,g,i,j⟩

theorem kept_loc (h : w ∈ Line.kept b z l) : InRow b z l.len w := by
  induction l generalizing b with
  | last => exact chunk_loc h
  | cons c a l ih =>
    rw [Line.len]
    rcases mem_union.mp h with g|g
    · have k := chunk_loc g
      refine ⟨k.1,k.2.1,?_,?_,k.2.2.2.2⟩ <;> have := k.2.2.1 <;> have := k.2.2.2.1 <;> omega
    have k := ih g
    refine ⟨k.1,k.2.1,?_,?_,k.2.2.2.2⟩ <;> have := k.2.2.1 <;> have := k.2.2.2.1 <;> omega

theorem solid_span (m : ℕ) : Lower.span (solid m) = m-1 := by
  unfold Lower.span solid
  induction m-1 with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,body,ih]

theorem retained (c : Chunk) (b z : ℤ) : c.m ≤ (c.sites b z).card := by
  obtain ⟨v,d,e,_,_⟩ := c.placed b z
  have g : (range c.m).image (fun i => site (v i)) ⊆ c.sites b z := by
    intro w h
    obtain ⟨i,r,rfl⟩ := mem_image.mp h
    rw [mem_range] at r
    exact c.member.mpr (d.inside _ (by rw [solid_span]; omega))
  have t := card_le_card g
  rw [card_image_of_injOn,card_range] at t
  · exact t
  intro i a j h k
  simp only [mem_coe,mem_range] at a h
  exact e _ (by rw [solid_span]; omega) _ (by rw [solid_span]; omega) (site_injective k)

theorem kept_size (l : Line) (b z : ℤ) :
    tally Chunk.m l.chunks ≤ (Line.kept b z l).card := by
  induction l generalizing b with
  | last c => simpa [Line.chunks,tally,Line.kept] using retained c b z
  | cons c a l ih =>
    rw [Line.chunks,tally_cons,Line.kept,card_union_of_disjoint]
    · exact Nat.add_le_add (retained ..) (ih _)
    apply disjoint_left.mpr
    intro w g h
    exact (not_lt.mpr (kept_loc h).2.2.1) (chunk_loc g).2.2.2.1

end Missing
end

end Tiles

end HP3D.Profile.Runs
