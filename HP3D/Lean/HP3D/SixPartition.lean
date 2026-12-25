module

public import HP3D.SixAcross

/-! Decompose a disjoint union of site sets by height. The diagonal and the two oriented copies of all selected upward crossings never overlap. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts MaskRows
noncomputable section
namespace Missing

variable {ι : Type} [Fintype ι] (D : ι → Finset Site)

theorem disjoint {z : ι → ℤ} (e : Function.Injective z)
    (p : ∀ i, planar (D i) (z i)) :
    (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D := by
  intro i _ j _ n
  apply disjoint_left.mpr
  intro x a b
  have := p i x a
  have := p j x b
  exact n (e (by omega))

theorem partition (d : (↑(univ : Finset ι) : Set ι).PairwiseDisjoint D) :
    volume (univ.biUnion D) = ∑ i, ∑ j, links (D i) (D j) := by
  have h (s : Finset Site) : links (univ.biUnion D) s = ∑ i, links (D i) s := by
    unfold links
    exact sum_biUnion d
  change links _ _ = _
  rw [h]
  apply sum_congr rfl
  intro i _
  rw [links_comm,h]
  exact sum_congr rfl fun j _ => links_comm ..

theorem account {z : ι → ℤ} (e : Function.Injective z)
    (p : ∀ i, planar (D i) (z i))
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
  rw [partition D (disjoint D e p),two_mul,← w]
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

end Missing
end

end Tiles

end HP3D.Profile.Runs
