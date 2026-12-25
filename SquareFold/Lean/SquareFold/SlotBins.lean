module

public import SquareFold.SlotGap

/-! Only one Y unit meeting isolated Y sites per live Y bin can
also label a live X bin. Count the union of the two sets of units. -/
@[expose] public section
namespace SquareFold.Units.Arc
open SquareHP Swing
variable {w : Word} {A B : Finset (Idx w)} {rev : Bool}

private theorem distinct_gaps {R : Finset ℤ} {x y u v : ℤ}
    (a : x ∉ R) (b : y ∉ R)
    (i : u ∈ R) (j : v ∈ R) (h : between x u y) (k : between y v x) :
    predecessor R x ≠ predecessor R y := by
  intro eq
  have m := predecessor_mem (show R.Nonempty from ⟨u,i⟩) x
  have q : predecessor R x = u ∨ between (predecessor R x) x u :=
    or_iff_not_imp_left.mpr (next_order m i rfl a)
  have r : predecessor R x = v ∨ between (predecessor R x) y v :=
    or_iff_not_imp_left.mpr (next_order m j eq.symm b)
  have q' : predecessor R x = u ∨ between (predecessor R x) y u :=
    or_iff_not_imp_left.mpr (next_order m i eq.symm b)
  have r' : predecessor R x = v ∨ between (predecessor R x) x v :=
    or_iff_not_imp_left.mpr (next_order m j rfl a)
  unfold between at *
  omega

theorem both_bins (d : Disjoint A B) (s : EvenSpace (X rev B)) (pos : 0 < A.card) :
    (liveLabels rev A B ∩ occupied rev A B).card ≤ (lengthsY rev A B).length := by
  rw [lengthsY,bin_card]
  have sites : ∀ x ∈ liveLabels rev A B ∩ occupied rev A B,
      ∃ y ∈ X rev (isolated B A), labelAt rev B y = x :=
    fun _ h => Finset.mem_image.mp (Finset.mem_inter.mp h).2
  choose! f hf hlabel using sites
  apply Finset.card_le_card_of_injOn (fun x => predecessor (armA rev A) (f x))
  · intro x m
    obtain ⟨u,b,e⟩ := Finset.mem_image.mp (hf x m)
    refine Finset.mem_filter.mpr ⟨predecessor_mem ?_ _, Finset.card_pos.mpr
      ⟨u,Finset.mem_filter.mpr ⟨b,by unfold ownerY; rw [e]⟩⟩⟩
    rw [← Finset.card_pos,cardA]
    have := limits A
    omega
  intro x hx y hy eq
  have px := (Finset.mem_inter.mp hx).1
  have py := (Finset.mem_inter.mp hy).1
  by_contra n
  obtain ⟨u,a,h⟩ := marked_gap d s (hf x hx) (hf y hy) (hlabel x hx) (hlabel y hy)
    (Finset.mem_filter.mp px).1 py n
  obtain ⟨v,b,k⟩ := marked_gap d s (hf y hy) (hf x hx) (hlabel y hy) (hlabel x hx)
    (Finset.mem_filter.mp py).1 px (Ne.symm n)
  exact distinct_gaps (fun p => (sep_coord d.symm (hf x hx) (head_mem p)).1 rfl)
    (fun p => (sep_coord d.symm (hf y hy) (head_mem p)).1 rfl) a b h k eq

theorem reverse_gap (rev : Bool) (d : Disjoint A B) (sides : Alignment.Sides A B)
    (pos : 0 < A.card) :
    ((lengthsX rev A B).length:ℤ) ≤ (lengthsY rev A B).length + (units B:ℤ) -
      (((isolated B A).card:ℤ)+1)/2 := by
  obtain ⟨_,_,s⟩ := sides
  have bound := both_bins d (evenSpace_X s rev) pos
  have sub : liveLabels rev A B ∪ occupied rev A B ⊆ armB rev B := by
    apply Finset.union_subset (Finset.filter_subset _ _)
    intro x m
    obtain ⟨y,p,rfl⟩ := Finset.mem_image.mp m
    exact (label_data p).1
  have t := Finset.card_le_card sub
  rw [cardB] at t
  have e : (lengthsX rev A B).length = (liveLabels rev A B).card := bin_card _ _
  have := occupied_count rev A B
  have := Finset.card_union_add_card_inter (liveLabels rev A B) (occupied rev A B)
  omega

end SquareFold.Units.Arc
