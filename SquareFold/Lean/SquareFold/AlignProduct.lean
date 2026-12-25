module

public import SquareFold.AlignEdges

/-! For either orientation, the incidences in the full product
of cells sum to the exact count of center-to-partner edges. -/
@[expose] public section
namespace SquareFold.Alignment
open SquareHP SquareFold.Units

def outgoing (single : ℤ → Bool) (a b : Cell ℤ ℤ) :=
  zeroOpt (fun y => incidence a.slot.center y (single y)) b.slot.partner

theorem outgoing_nonneg (s : ℤ → Bool) (a b : Cell ℤ ℤ) :
    0 ≤ outgoing s a b := by
  unfold outgoing
  cases b.slot.partner with
  | none => exact le_rfl
  | some => exact incidence_nonneg _ _ _

theorem cell_product (A B : Reading ℤ ℤ) :
    cross A.cells B.cells (outgoing B.single) =
      cross (xs A.order) (ys B.order) (fun x y => incidence x y (B.single y)) := by
  have x : (A.cells.map (Slot.center ∘ Cell.slot)).Perm (xs A.order) := by
    rw [← List.map_map,A.slots]
    exact (rows A.positive).1.perm.symm
  have y : (B.cells.filterMap (Slot.partner ∘ Cell.slot)).Perm (ys B.order) := by
    rw [← List.filterMap_map,B.slots]
    exact (rows B.positive).2.perm.symm
  rw [← cross_perm x y]
  simp only [cross,sum_some]
  simp only [tally,List.map_map,Function.comp_def]
  rfl

variable {w : Word} {A B : Finset (Idx w)}

theorem reading_edges (d : Disjoint A B) (h : units B < units A) (rev : Bool) :
    cross (reading d h rev).cells (reading d h (!rev)).cells
      (outgoing (reading d h (!rev)).single) = ((edges (centers A) B).card:ℤ) := by
  rw [cell_product]
  obtain ⟨a,b,_,_⟩ := inventories (disjoint d rev)
  obtain ⟨_,_,c,e⟩ := inventories (disjoint d (!rev))
  change cross (xs (inventory A B rev)) (ys (inventory A B (!rev)))
    (fun x y => incidence x y (single (X (!rev) B) y)) = _
  simp only [cross,inventory,tally,← List.sum_toFinset _ a,← List.sum_toFinset _ c,b,e]
  exact all_edges _ _ _

end SquareFold.Alignment
