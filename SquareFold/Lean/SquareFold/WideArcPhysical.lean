module

public import SquareFold.ArcPhysicalPair
public import SquareFold.WideGap
public import SquareFold.WideArcPeak

/-! Transfer the interval bounds at 16 matches to physical bins. -/
@[expose] public section
namespace SquareFold.Swing.Arcs
open SquareHP SquareFold.Units Large
variable {w : Word} {A B D : Finset (Idx w)} {rev : Bool} {u : ℤ}

theorem wide_pair (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) 15)
    {c : ℤ} (parts : Parts (lengthsY rev A B) c)
    (size : ((mids rev B).card = 21 ∧ units B = 22 ∧ 38 ≤ units A ∧ c ≤ 13) ∨
      ((mids rev B).card = 20 ∧ units B = 23 ∧ 39 ≤ units A ∧ c ≤ 14)) :
    PairLimit (lengthsY rev A B) 23 := by
  rw [PairLimit,lengthsY,bins,List.pairwise_map]
  apply (Finset.sort_nodup _ _).pairwise_of_forall_ne
  intro v i w j n
  have l1 := parts.cap _ (List.mem_map_of_mem i)
  have l2 := parts.cap _ (List.mem_map_of_mem j)
  rw [Finset.mem_sort] at i j
  by_contra! no
  have := mid_count rev B
  obtain ⟨_,_,_,_,_,_,fr,ha,hc,order,x,y,f1,f2,f3⟩ :=
    bin_groups s d l r (Finset.mem_filter.mp i).1 (Finset.mem_filter.mp j).1 n
      (by omega) (by omega)
  exact fr.wide z ha hc order (by unfold Crowded; omega)

theorem wide_peak (s : Alignment.Sides A B) (d : Disjoint A B)
    (l : A ⊆ D) (r : B ⊆ D) (z : Limited (Sites.board rev D) 15)
    (i : u ∈ armB rev B) (many : 16 < (mids rev B).card) :
    ((mids rev B).card = 19 → 39 ≤ units A → (outX rev A B u:ℤ) ≤ 14 + lost A B) ∧
    ((mids rev B).card = 20 → 38 ≤ units A → (outX rev A B u:ℤ) ≤ 13 + lost A B) ∧
    ((mids rev B).card = 20 → 39 ≤ units A → (outX rev A B u:ℤ) ≤ 11 + lost A B) ∧
    ((mids rev B).card = 21 → 37 ≤ units A → (outX rev A B u:ℤ) ≤ 10 + lost A B) := by
  obtain ⟨x,t,k,zero,last,low⟩ := physical_slot s d l r z (by decide) i many
  refine ⟨?_,?_,?_,?_⟩
  · intro eq big
    rw [eq] at k last
    have := k.peak19_39 (by omega)
    omega
  · intro eq big
    rw [eq] at k last
    have := k.peak20_38 (by omega)
    omega
  · intro eq big
    rw [eq] at k last
    have := k.peak20_39 (by omega)
    omega
  intro eq big
  rw [eq] at k last
  have := k.peak21_37 (by omega)
  omega

end SquareFold.Swing.Arcs
