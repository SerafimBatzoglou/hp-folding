module

public import SquareFold.Capacity
public import Mathlib.Data.Finset.Sort

/-! The algorithm keeps the first requested H sites of each color.
All positions, even the unselected ones, still belong to the walk. -/
@[expose] public section
namespace SquareFold
open SquareHP

variable {w : Word}

/-- Score counting only the sites of a selection. -/
def paid (f : Fold w) (s : Finset (Idx w)) : ℕ :=
  ∑ i ∈ s, (s.filter fun j => i.val + 1 < j.val ∧ Adj (f.pos i) (f.pos j)).card

theorem paid_mono (f : Fold w) {s t : Finset (Idx w)} (st : s ⊆ t) :
    paid f s ≤ paid f t := by
  unfold paid
  refine le_trans ?_ (Finset.sum_le_sum_of_subset st)
  apply Finset.sum_le_sum
  intro i _
  exact Finset.card_le_card (Finset.filter_subset_filter _ st)

theorem restore (f : Fold w) {s : Finset (Idx w)} (h : s ⊆ hs w) :
    paid f s ≤ f.score := paid_mono f h

def first (s : Finset (Idx w)) (n : ℕ) := ((s.sort (· ≤ ·)).take n).toFinset

theorem first_sub (s : Finset (Idx w)) (n : ℕ) : first s n ⊆ s := by
  intro i hi
  exact (Finset.mem_sort _).mp (List.mem_of_mem_take (List.mem_toFinset.mp hi))

theorem first_card (s : Finset (Idx w)) {n : ℕ} (hn : n ≤ s.card) :
    (first s n).card = n := by
  unfold first
  have nd := (s.sort_nodup (· ≤ ·)).sublist (List.take_sublist n _)
  rw [List.toFinset_card_of_nodup nd, List.length_take, Finset.length_sort, min_eq_left hn]

/-- Break ties in favor of the even indices. -/
def smallColor (w : Word) : Bool := decide ((side w true).card ≤ (side w false).card)

theorem small_card (w : Word) : (side w (smallColor w)).card = lo w := by
  unfold smallColor lo
  by_cases e : (side w true).card ≤ (side w false).card
  · simp [e]
  · simp [e,min_eq_right (le_of_not_ge e)]

theorem other_card (w : Word) : (side w (!smallColor w)).card = hi w := by
  unfold smallColor hi
  by_cases e : (side w true).card ≤ (side w false).card
  · simp [e]
  · simp [e,max_eq_left (le_of_not_ge e)]

def leftSites (w : Word) (c : ℕ) := first (side w (smallColor w)) ((c - 1) / 2)
def rightSites (w : Word) (c : ℕ) := first (side w (!smallColor w)) (c / 2)
def selected (w : Word) (c : ℕ) := leftSites w c ∪ rightSites w c

theorem selected_sub (w : Word) (c : ℕ) : selected w c ⊆ hs w := by
  rw [← split_side w (smallColor w)]
  exact Finset.union_subset_union (first_sub _ _) (first_sub _ _)

theorem sizes {c : ℕ} (hc : c ≤ cap w) :
    (leftSites w c).card = (c-1)/2 ∧ (rightSites w c).card = c/2 := by
  constructor
  · apply first_card
    rw [small_card]
    unfold cap at hc
    split at hc <;> omega
  · apply first_card
    rw [other_card]
    unfold cap at hc
    have hl : lo w ≤ hi w := min_le_max
    split at hc <;> omega

theorem selected_size {c : ℕ} (hc : c ≤ cap w) : (selected w c).card = c-1 := by
  have d : Disjoint (leftSites w c) (rightSites w c) :=
    (disjoint_side w (smallColor w)).mono (first_sub _ _) (first_sub _ _)
  rw [selected,Finset.card_union_of_disjoint d,(sizes hc).1,(sizes hc).2]
  omega

theorem tie_all {c : ℕ} (eq : c = cap w) (odd : c % 2 = 1) :
    selected w c = hs w := by
  apply Finset.eq_of_subset_of_card_le (selected_sub w c)
  rw [selected_size eq.le, ← split_side w (smallColor w),
    Finset.card_union_of_disjoint (disjoint_side _ _),small_card,other_card]
  have hl : lo w ≤ hi w := min_le_max
  unfold cap at eq
  split at eq <;> omega

end SquareFold
