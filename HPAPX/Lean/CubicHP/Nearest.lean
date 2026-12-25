module

public import CubicHP.InnerCode

/-! Decode by a scan of the binary labels, retaining the closest
    codeword. Each mistaken symbol costs at least a quarter block. -/
@[expose] public section
namespace CubicHP.Witness
open Clause Constraint
variable {k n : ℕ}

theorem distance_triangle (x y z : Assignment n) :
    distance x z ≤ distance y x + distance y z := by
  unfold distance
  refine (Finset.card_le_card ?_).trans (Finset.card_union_le _ _)
  intro i m
  simp only [Finset.mem_union,Finset.mem_filter,Finset.mem_univ,true_and] at m ⊢
  by_cases h : y i = x i
  · exact .inr (h.symm ▸ m)
  · exact .inl h

/-- Package the winner to complete the recursive search before looking
    up any of its bits. -/
structure Candidate (k : ℕ) where
  bits : Assignment k

def closest (y : Assignment (2^k)) : List (Assignment k) → Candidate k
  | [] => ⟨fun _ => 0⟩
  | a::as => let b := closest y as
             if distance y (book a) ≤ distance y (book b.bits) then ⟨a⟩ else b

theorem closest_min (y : Assignment (2^k)) (xs : List (Assignment k)) (a : Assignment k)
    (m : a ∈ xs) : distance y (book (closest y xs).bits) ≤ distance y (book a) := by
  induction xs with
  | nil => contradiction
  | cons b bs ih =>
    rw [closest]
    rcases List.mem_cons.mp m with rfl|m
    · split <;> try dsimp only
      all_goals omega
    · have := ih m
      split <;> try dsimp only
      all_goals omega

def nearest (y : Assignment (2^k)) : Assignment k :=
  (closest y (List.ofFn finFunctionFinEquiv.symm)).bits

theorem nearest_min (y : Assignment (2^k)) (a : Assignment k) :
    distance y (book (nearest y)) ≤ distance y (book a) :=
  closest_min _ _ a (List.mem_ofFn.mpr (finFunctionFinEquiv.symm.surjective a))

theorem mistake {y : Assignment (2^k)} {x : Assignment k} (bad : nearest y ≠ x) :
    2^k ≤ 4 * distance y (book x) := by
  have := distance_triangle (book (nearest y)) y (book x)
  have := distance_book bad
  have := nearest_min y x
  omega

end CubicHP.Witness
