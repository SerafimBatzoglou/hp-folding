module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Int.Basic

/-! Pair from the far end of every spacing-two cluster. A run of odd
size has exactly one singleton at its near end. The reading direction
has already been absorbed in the integer coordinate. -/
@[expose] public section
namespace SquareFold.Units

/-- The returned sites are precisely the first sites of doubles. -/
def pairs (s : Finset ℤ) : Finset ℤ :=
  if h : s.Nonempty then
    let x := s.max' h
    if x-2 ∈ s then insert (x-2) (pairs ((s.erase x).erase (x-2)))
    else pairs (s.erase x)
  else ∅
termination_by s.card
decreasing_by
  · exact Finset.card_lt_card (Finset.ssubset_of_subset_of_ssubset (Finset.erase_subset _ _)
      (Finset.erase_ssubset (s.max'_mem h)))
  exact Finset.card_lt_card (Finset.erase_ssubset (s.max'_mem h))

theorem criterion (s : Finset ℤ) (y : ℤ) :
    y ∈ pairs s ↔ y ∈ s ∧ y+2 ∈ s ∧ y+2 ∉ pairs s := by
  induction s using Finset.strongInductionOn generalizing y with
  | _ s ih =>
    by_cases nonempty : s.Nonempty
    · let x := s.max' nonempty
      have hx : x ∈ s := s.max'_mem nonempty
      have upper : ∀ u ∈ s, u ≤ x := fun u hu => Finset.le_max' s u hu
      rw [pairs,dite_eq_left nonempty]
      dsimp only
      by_cases double : x-2 ∈ s
      · let r := (s.erase x).erase (x-2)
        have lt : r ⊂ s := Finset.ssubset_of_subset_of_ssubset
          (Finset.erase_subset _ _) (Finset.erase_ssubset hx)
        have rule (k : ℤ) := ih r lt k
        have rest (k : ℤ) : k ∈ r ↔ k ≠ x-2 ∧ k ≠ x ∧ k ∈ s := by
          simp only [r,Finset.mem_erase]
        rw [ite_eq_left double]
        change y ∈ insert (x-2) (pairs r) ↔ y ∈ s ∧ y+2 ∈ s ∧ y+2 ∉ insert (x-2) (pairs r)
        rw [Finset.mem_insert,Finset.mem_insert,rule y,rest,rest]
        have last : x ∉ pairs r := fun h => (rest x).mp ((rule x).mp h).1 |>.2.1 rfl
        by_cases e : y=x-2
        · subst y
          rw [show x-2+2=x by omega]
          exact iff_of_true (Or.inl rfl) ⟨double,hx,fun h => last (h.resolve_left (by omega))⟩
        have step : y+2 ∈ s → y ≠ x := fun h => by have := upper _ h; omega
        exact ⟨fun h => by
          obtain ⟨u,v,c⟩ := h.resolve_left e
          exact ⟨u.2.2,v.2.2,not_or.mpr ⟨v.1,c⟩⟩,
          fun ⟨u,v,c⟩ => Or.inr ⟨⟨e,step v,u⟩,⟨(not_or.mp c).1,by omega,v⟩,(not_or.mp c).2⟩⟩
      rw [ite_eq_right double]
      have rule (k : ℤ) := ih _ (Finset.erase_ssubset hx) k
      change y ∈ pairs (s.erase x) ↔ y ∈ s ∧ y+2 ∈ s ∧ y+2 ∉ pairs (s.erase x)
      rw [rule y,Finset.mem_erase,Finset.mem_erase]
      refine ⟨fun ⟨u,v,c⟩ => ⟨u.2,v.2,c⟩,?_⟩
      rintro ⟨u,v,c⟩
      have := upper _ v
      exact ⟨⟨by omega,u⟩,⟨fun e => double ((show y=x-2 by omega) ▸ u),v⟩,c⟩
    have eq : s = ∅ := Finset.not_nonempty_iff_eq_empty.mp nonempty
    subst s
    rw [pairs,dite_eq_right nonempty]
    simp

end SquareFold.Units
