module

public import SquareFold.ArcPhysicalPair
public import SquareFold.CloseSum

/-! Charge both bins for the singletons only once. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}

theorem close_y_pair (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Near.Low (Sites.board rev D) 12)
    {c : ℤ} (parts : Parts (lengthsY rev A B) c)
    {j : ℕ} (size : TwoBounds (mids rev B).card (units A) j) (cap : c ≤ 2*j) :
    PairLimit (lengthsY rev A B) (2*(j:ℤ)+units B-(mids rev B).card) := by
  rw [PairLimit,lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro v i w h n
  have l1 := parts.cap _ (List.mem_map_of_mem i)
  have l2 := parts.cap _ (List.mem_map_of_mem h)
  rw [Finset.mem_sort] at i h
  by_contra! no
  have := mid_count rev B
  obtain ⟨_,_,_,_,_,_,fr,ha,hc,order,x,y,f1,f2,f3⟩ :=
    bin_groups s d l r (Finset.mem_filter.mp i).1 (Finset.mem_filter.mp h).1 n
      (by omega) (by omega)
  have := fr.close_sum z ha hc order (j := j) (by rw [x,y]; exact size)
  omega

end SquareFold.Swing.Arcs
