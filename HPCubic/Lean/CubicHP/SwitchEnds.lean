module

public import CubicHP.SwitchOrder

/-! Discard the two extreme switches. The discarded charge is at
most 16 thirds even when the list has only one switch. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier
noncomputable section
open Finset Circle

def interior (w : Word) := (linear w).filter fun k =>
  (∃ a ∈ linear w, a < k) ∧ (∃ b ∈ linear w, k < b)

theorem ends_card (w : Word) : ((linear w) \ (interior w)).card ≤ 2 := by
  by_cases h : (linear w).Nonempty
  · let a := (linear w).min' h
    let b := (linear w).max' h
    have sub : linear w \ interior w ⊆ {a,b} := by
      intro k hk
      obtain ⟨m,n⟩ := mem_sdiff.mp hk
      have lo : a ≤ k := min'_le _ _ m
      have hi : k ≤ b := le_max' _ _ m
      by_contra e
      simp only [mem_insert,mem_singleton] at e
      exact n (mem_filter.mpr ⟨m,⟨a,min'_mem _ h,by omega⟩,b,max'_mem _ h,by omega⟩)
    apply le_trans (card_le_card sub)
    simpa only [card_singleton] using card_insert_le a {b}
  rw [not_nonempty_iff_eq_empty.mp h]
  simp

theorem fee_bound (w : Word) (k : ℕ) : fee w k ≤ 8 := by
  unfold fee bill
  dsimp only
  split_ifs <;> decide

def inside (w : Word) := ∑ k ∈ interior w, fee w k

theorem retained_bound (w : Word) :
    (LocalPlan.plans w).price w ≤ inside w + 16 := by
  apply (actual_price w).trans
  apply (linear_bound w).trans
  have h : interior w ⊆ linear w := filter_subset _ _
  rw [← sum_sdiff h]
  have a := sum_le_card_nsmul (linear w \ interior w) (fee w) 8 (fun k _ => fee_bound w k)
  rw [smul_eq_mul] at a
  have := ends_card w
  rw [Nat.add_comm]
  apply Nat.add_le_add_left
  exact le_trans a (by omega)

theorem inner_sites {w : Word} {k : ℕ} (h : k ∈ interior w) :
    Retain.stamp w k % 2 = 0 ∧ Retain.stamp w (k+1) % 2 = 1 ∧
    (∃ i < k, Retain.stamp w i % 2 = 1) ∧
    (∃ j < size w, k+1 < j ∧ Retain.stamp w j % 2 = 0) := by
  obtain ⟨l,⟨a,x,u⟩,b,y,v⟩ := mem_filter.mp h
  obtain ⟨m,e,o⟩ := mem_filter.mp l
  obtain ⟨_,_,r⟩ := mem_filter.mp x
  obtain ⟨n,t,_⟩ := mem_filter.mp y
  have := mem_range.mp m
  have z := mem_range.mp n
  have r' : Retain.stamp w (a+1) % 2 = 1 := r.resolve_left (by omega)
  have o' : Retain.stamp w (k+1) % 2 = 1 := o.resolve_left (by omega)
  have d : a+1 ≠ k := fun q => by rw [q,e] at r'; contradiction
  have f : k+1 ≠ b := fun q => by rw [q,t] at o'; contradiction
  exact ⟨e,o',⟨a+1,by omega,r'⟩,b,z,by omega,t⟩

end
end CubicHP.Ratio.Frontier
