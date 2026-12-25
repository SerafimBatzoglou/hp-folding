module

public import FccHP.ClauseRecovery

/-! Return a single assignment minimizing failures among all copies
and a fixed fallback. This scan does not use the solvable prefix. -/
@[expose] public section
namespace FccHP.Clause
variable {v l B : ℕ} {F : Formula v l} {x y : Occ l} {a : Fin v → Bool}

abbrev Assignment (v : ℕ) := Fin v → Bool

def better (F : Formula v l) (a b : Assignment v) :=
  if (failures F a).card ≤ (failures F b).card then a else b

def pick (F : Formula v l) {n : ℕ} (S : Fin n → Assignment v) :=
  (List.ofFn S).foldl (better F) (fun _ => false)

theorem better_card (F : Formula v l) (a b : Assignment v) :
    (failures F (better F a b)).card = min (failures F a).card (failures F b).card := by
  unfold better
  split
  · exact (min_eq_left ‹_›).symm
  exact (min_eq_right (le_of_not_ge ‹_›)).symm

theorem scan_bound (F : Formula v l) (L : List (Assignment v)) (a b : Assignment v)
    (h : b = a ∨ b ∈ L) :
    (failures F (L.foldl (better F) a)).card ≤ (failures F b).card := by
  induction L generalizing a b with
  | nil =>
    obtain rfl : b = a := by simpa using h
    exact le_rfl
  | cons c L ih =>
    rw [List.foldl_cons]
    rcases h with rfl | t
    · exact (ih _ _ (.inl rfl)).trans (by rw [better_card]; exact min_le_left _ _)
    rcases List.mem_cons.mp t with rfl | t
    · exact (ih _ _ (.inl rfl)).trans (by rw [better_card]; exact min_le_right _ _)
    exact ih _ _ (.inr t)

theorem pick_bound (F : Formula v l) {n : ℕ} (S : Fin n → Assignment v) (j : Fin n) :
    (failures F (pick F S)).card ≤ (failures F (S j)).card :=
  scan_bound F _ _ _ (.inr (List.mem_ofFn.mpr ⟨j,rfl⟩))

end FccHP.Clause
