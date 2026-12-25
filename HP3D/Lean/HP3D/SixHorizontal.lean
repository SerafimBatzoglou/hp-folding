module

public import HP3D.SixAdjacent

/-! Every same-depth refund in a row comes from a separate FCC edge, by partitioning the layer into consecutive chunks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

theorem split_layer (c : Chunk) (l : List Chunk) (b z : ℤ) (f : Bool) :
    layer (c::l) b z f = layer [c] b z f ∪ layer l (b+c.n) z f ∧
    Disjoint (layer [c] b z f) (layer l (b+c.n) z f) := by
  constructor
  · simp [layer,mask,image_union]
  apply disjoint_left.mpr
  intro _ x y
  obtain ⟨u,g,rfl⟩ := exists_loc x
  obtain ⟨v,h,e⟩ := exists_loc y
  have := (loc_eq e).1
  have := (MaskRows.inside h).1
  have t := (MaskRows.inside g).2
  simp [tally] at t
  omega

theorem horizontal (l : List Chunk) (b z : ℤ) (f : Bool) :
    2*(tally (within f) l + adjacentSum (beside f) l) ≤ volume (layer l b z f) := by
  induction l generalizing b with
  | nil => exact Nat.zero_le _
  | cons c l ih =>
    rw [tally_cons]
    cases l with
    | nil =>
      simp [tally,adjacentSum]
      exact internal b z c f
    | cons d l =>
      obtain ⟨a,h⟩ := split_layer c (d::l) b z f
      rw [a,volume_union h,adjacentSum]
      have := ih (b+c.n)
      have := internal b z c f
      have := crossing b z c d l f
      omega

theorem flat (l : List Chunk) (b z : ℤ) :
    2*(tally short l + adjacentSum cutPair l) ≤ volume (layer l b z false) ∧
    2*adjacentSum markPair l ≤ volume (layer l b z true) := by
  refine ⟨horizontal l b z false,?_⟩
  exact le_trans (Nat.mul_le_mul_left _ (Nat.le_add_left _ _)) (horizontal l b z true)

end Missing
end

end Tiles

end HP3D.Profile.Runs
