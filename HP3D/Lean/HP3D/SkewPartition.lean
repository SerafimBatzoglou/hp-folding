module

public import HP3D.SkewBulk

/-! Use the disjoint union identity for a general sequence of disjoint bands. The index increases by one along each designated link. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


variable {ι : Type} [Fintype ι] (D : ι → Finset Site)

theorem account {z : ι → ℤ} (p : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D)
    {I : Finset ι} {next : ι → ι} (g : ∀ i ∈ I, z (next i)=z i+1) :
    (∑ i, volume (D i)) + 2*(∑ i ∈ I, links (D i) (D (next i))) ≤
      volume (univ.biUnion D) := by
  let r := fun i j => if i ∈ I then (if next i=j then links (D i) (D j) else 0) else 0
  have t : ∑ i, ∑ j, r i j = ∑ i ∈ I, links (D i) (D (next i)) := by
    have h (i : ι) : ∑ j, r i j = if i ∈ I then links (D i) (D (next i)) else 0 := by
      by_cases u : i ∈ I <;> simp [r,u]
    simp [h]
  have v : ∑ i, ∑ j, r j i = ∑ i ∈ I, links (D i) (D (next i)) := by rw [sum_comm,t]
  have w : ∑ i, ∑ j, (if i=j then links (D i) (D j) else 0) = ∑ i, volume (D i) := by
    simp [Lower.volume,links]
  rw [Missing.partition D p,two_mul,← w]
  conv_lhs => rhs; lhs; rw [← t]
  conv_lhs => rhs; rhs; rw [← v]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  have u : i ∈ I → next i=j → z j=z i+1 := by rintro a rfl; exact g _ a
  have b : j ∈ I → next j=i → z i=z j+1 := by rintro a rfl; exact g _ a
  have k := links_comm (D j) (D i)
  unfold r
  by_cases a : i=j
  · subst j
    have h : i ∈ I → next i ≠ i := by intro f y; have := u f y; omega
    split_ifs <;> first | omega | contradiction | exact (h (by assumption) (by assumption)).elim
  rw [ite_eq_right a,zero_add,k]
  by_cases d : i ∈ I ∧ next i=j
  · have t : ¬ (j ∈ I ∧ next j=i) := by
      rintro ⟨c,r⟩
      have := b c r
      have := u d.1 d.2
      omega
    rw [ite_eq_left d.1,ite_eq_left d.2]
    split_ifs <;> first | omega | exact (t ⟨by assumption,by assumption⟩).elim
  split_ifs <;> first | omega | exact (d ⟨by assumption,by assumption⟩).elim

end HP3D.Profile.Runs.Skew
