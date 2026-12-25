module

public import SquareFold.FreeBill
public import SquareFold.DegreeOne

/-! Numerical lower bounds on both disjoint products. Charge at
most one long first mark to each singleton. -/
@[expose] public section
namespace SquareFold.Units.Bonus

variable {s t : Finset ℤ}

theorem free_count (s t : Finset ℤ) :
    ((pairs s).card:ℤ) - (marks s t).card + (both s t).card ≤ (freeD s t).card := by
  have := hits_card s t
  have k := Finset.card_le_card (Finset.inter_subset_right (s₁ := pairs s) (s₂ := hits s t))
  have := Finset.card_sdiff_add_card_inter (pairs s) (hits s t)
  unfold freeD
  omega

theorem long_count (s t : Finset ℤ) :
    max ((longBoth s t).card:ℤ)
      ((long s t).card + (longBoth s t).card - (2*(count s:ℤ)-s.card)) ≤ (longD s t).card := by
  have sub : long s t ∪ longBoth s t ⊆ longD s t ∪ (heads s \ pairs s) := by
    intro x h
    obtain ⟨a,b⟩ := long_first_iff.mp h
    by_cases i : x ∈ pairs s
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨i,a,b⟩)
    exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp a).1,fun e => b (start e)⟩,i⟩)
  have ds : Disjoint (long s t) (longBoth s t) :=
    (both_long s t).symm.mono_right (full_sub _ _)
  have z := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  rw [Finset.card_union_of_disjoint ds,Finset.card_sdiff_of_subset
    (show pairs s ⊆ heads s from fun _ h => pair_head h),card_heads] at z
  have := cover s
  have := pair_count s
  have := Finset.card_le_card (longBoth_sub s t)
  omega

theorem spare_le {i j p q : ℤ} (l : 0 ≤ i) (r : 0 ≤ j)
    (a : i ≤ p) (b : j ≤ q) : spare i j ≤ spare p q := by
  unfold spare
  by_cases f : i = 0
  · rw [f,zero_mul]
    omega
  by_cases g : j = 0
  · rw [g,mul_zero]
    omega
  apply max_le_max le_rfl
  linarith only [mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ j-1 by omega),
    mul_nonneg (sub_nonneg.mpr b) (show 0 ≤ p-1 by omega)]

def freeFloor (s t : Finset ℤ) :=
  max 0 (((pairs s).card:ℤ) - (marks s t).card + (both s t).card)

def longFloor (s t : Finset ℤ) :=
  max ((longBoth s t).card:ℤ)
    ((long s t).card + (longBoth s t).card - (2*(count s:ℤ)-s.card))

def floorPrice (s t : Finset ℤ) :=
  spare (longFloor s t) (freeFloor t s) + spare (freeFloor s t) (longFloor t s)

theorem floor_le (s t : Finset ℤ) : floorPrice s t ≤ supplement s t := by
  have f (a b : Finset ℤ) : freeFloor a b ≤ (freeD a b).card :=
    max_le (by omega) (free_count a b)
  have l (a b : Finset ℤ) : 0 ≤ longFloor a b := le_max_of_le_left (by omega)
  exact add_le_add (spare_le (l _ _) (le_max_left _ _) (long_count _ _) (f _ _))
    (spare_le (le_max_left _ _) (l _ _) (f _ _) (long_count _ _))

end SquareFold.Units.Bonus
