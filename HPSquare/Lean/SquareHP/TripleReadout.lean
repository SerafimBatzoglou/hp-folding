module

public import SquareHP.Occupancy

/-! The finite-set decoder after geometric assignment. A full frame
    carries exactly the three tokens of its original triple. -/
@[expose] public section
namespace SquareHP.Strip.Occupancy
variable {ι : Type} [DecidableEq ι] {F T C : Finset ι} {home : ι → ι}
  {triple : ι → Finset ι}

structure Placement (F T C : Finset ι) (triple : ι → Finset ι) (home : ι → ι) : Prop where
  size : ∀ i ∈ F, (triple i).card = 3
  token : ∀ j ∈ T, home j ∈ F
  cover : ∀ j ∈ C, home j ∈ F
  label : ∀ j ∈ T, j ∈ triple (home j)
  single : ∀ i ∈ C, ∀ j ∈ C, home i = home j → i = j
  separate : ∀ i ∈ C, ∀ j ∈ T, home i ≠ home j

def Matching (F : Finset ι) (triple : ι → Finset ι) (M : Finset ι) : Prop :=
  M ⊆ F ∧ (↑M : Set ι).PairwiseDisjoint triple

omit [DecidableEq ι] in
theorem empty_matching (F : Finset ι) (triple : ι → Finset ι) :
    Matching F triple ∅ := by
  refine ⟨Finset.empty_subset _,?_⟩
  intro i h
  exact False.elim (Finset.notMem_empty i h)

namespace Placement
variable (G : Placement F T C triple home)
include G

theorem subset (i : ι) : T.filter (fun j => home j = i) ⊆ triple i := by
  intro j m
  obtain ⟨h,u⟩ := Finset.mem_filter.mp m
  rw [← u]
  exact G.label j h

theorem assigned : Assigned F T C home := by
  refine ⟨G.token,G.cover,?_,?_,?_⟩
  · intro i h
    rw [← G.size i h]
    exact Finset.card_le_card (G.subset i)
  · intro i _
    apply Finset.card_le_one.mpr
    intro x hx y hy
    obtain ⟨a,b⟩ := Finset.mem_filter.mp hx
    obtain ⟨c,d⟩ := Finset.mem_filter.mp hy
    exact G.single x a y c (b.trans d.symm)
  intro i _
  by_cases h : load C home i = 0
  · exact .inl h
  right
  unfold load at h ⊢
  obtain ⟨x,a⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h)
  obtain ⟨u,b⟩ := Finset.mem_filter.mp a
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨v,c⟩ := Finset.mem_filter.mp hy
  exact G.separate x u y v (b.trans c.symm)

theorem exact_labels {i : ι} (m : i ∈ full F T home) :
    T.filter (fun j => home j = i) = triple i := by
  obtain ⟨h,u⟩ := Finset.mem_filter.mp m
  apply Finset.eq_of_subset_of_card_le (G.subset i)
  rw [G.size i h]
  exact le_of_eq u.symm

theorem matching : Matching F triple (full F T home) := by
  refine ⟨Finset.filter_subset _ _,?_⟩
  intro i m k u ne
  change Disjoint (triple i) (triple k)
  rw [← G.exact_labels m,← G.exact_labels u]
  exact Finset.disjoint_left.mpr fun _ a b =>
    ne ((Finset.mem_filter.mp a).2.symm.trans (Finset.mem_filter.mp b).2)

end Placement
end SquareHP.Strip.Occupancy
