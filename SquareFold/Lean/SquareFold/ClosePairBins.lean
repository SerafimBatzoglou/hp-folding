module

public import SquareFold.CloseOrigin
public import SquareFold.BinMinimum

/-! Count omitted centers once for the union of two labels. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large Near
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {L : ℕ}

theorem close_pair_bins (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Low (Sites.board rev D) 12)
    (c : PairCase (mids rev B).card (units A) L) :
    PairLimit (lengthsX rev A B) (lost A B+L) := by
  rw [PairLimit,lengthsX,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro x i y h n
  rw [Finset.mem_sort] at i h
  have e := picked_size rev A B n
  rw [picked,joined,Finset.inter_union_distrib_left,X,Finset.image_union] at e
  change (outX rev A B x:ℤ)+outX rev A B y ≤
    ((oneBin rev A B x ∪ oneBin rev A B y).card:ℤ)+lost A B at e
  have := (physical s d l r rev).two_bunches z (L := L) (by rw [X_card,center_card]; exact c)
    (one_bunch s d (Finset.mem_filter.mp i).1) (one_bunch s d (Finset.mem_filter.mp h).1)
  omega

end SquareFold.Swing.Arcs
