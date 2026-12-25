module

public import CubicHP.Recovery
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Global loss on a set of distinct input symbols bounds the number
    of input-port pairs involved in output collisions, including all
    positions of groups with more than two preimages. -/
@[expose] public section
namespace CubicHP.Code
variable {α β : Type} [DecidableEq β]

def duplicates (s : Finset α) (f : α → β) :=
  s.filter fun a => 1 < (s.filter fun b => f b = f a).card

theorem duplicate_of_eq {s : Finset α} {f : α → β} {a b : α}
    (ha : a ∈ s) (hb : b ∈ s) (ne : a ≠ b) (eq : f a = f b) : a ∈ duplicates s f :=
  Finset.mem_filter.mpr ⟨ha,Finset.one_lt_card.mpr ⟨a,Finset.mem_filter.mpr ⟨ha,rfl⟩,
    b,Finset.mem_filter.mpr ⟨hb,eq.symm⟩,ne⟩⟩

theorem duplicate_bound (s : Finset α) (f : α → β) :
    (duplicates s f).card + 2*(s.image f).card ≤ 2*s.card := by
  let t := s.image f
  have send : Set.MapsTo f ↑s ↑t := fun _ h => Finset.mem_image_of_mem _ h
  have sub : duplicates s f ⊆ s := Finset.filter_subset ..
  have send' : Set.MapsTo f ↑(duplicates s f) ↑t := fun _ h => send (sub h)
  have each (y : β) (hy : y ∈ t) :
      ((duplicates s f).filter fun a => f a = y).card + 2 ≤
        2 * (s.filter fun a => f a = y).card := by
    obtain ⟨x,hx,rfl⟩ := Finset.mem_image.mp hy
    have n := Finset.card_pos.mpr (show (s.filter fun a => f a = f x).Nonempty from
      ⟨x,Finset.mem_filter.mpr ⟨hx,rfl⟩⟩)
    have le := Finset.card_le_card (Finset.filter_subset_filter (fun a => f a = f x) sub)
    by_cases one : (s.filter fun a => f a = f x).card ≤ 1
    · have empty : ((duplicates s f).filter fun a => f a = f x) = ∅ := by
        apply Finset.eq_empty_of_forall_notMem
        intro a ha
        obtain ⟨m,e⟩ := Finset.mem_filter.mp ha
        have hi := (Finset.mem_filter.mp m).2
        rw [e] at hi
        omega
      rw [empty,Finset.card_empty]; omega
    · omega
  have sum := Finset.sum_le_sum each
  rw [Finset.sum_add_distrib,← Finset.mul_sum,← Finset.card_eq_sum_card_fiberwise send',
    ← Finset.card_eq_sum_card_fiberwise send,Finset.sum_const,nsmul_eq_mul,Nat.cast_id,
    Nat.mul_comm _ 2] at sum
  exact sum

variable {q bound D : ℕ}

def Expands (γ : α × Fin q → β) (bound D : ℕ) :=
  ∀ s : Finset α, s.card ≤ bound →
    D*(s.card*q) ≤ D*((s ×ˢ Finset.univ).image γ).card + s.card*q

theorem Expands.duplicates_le {γ : α × Fin q → β} (h : Expands γ bound D)
    {s : Finset α} (le : s.card ≤ bound) :
    D * (duplicates (s ×ˢ Finset.univ) γ).card ≤ 2*(s.card*q) := by
  have u := Nat.mul_le_mul_left D (duplicate_bound (s ×ˢ Finset.univ) γ)
  rw [Finset.card_product,Finset.card_fin,Nat.mul_add,Nat.mul_left_comm D 2,
    Nat.mul_left_comm D 2] at u
  have := h s le
  omega

end CubicHP.Code
