import Validation.Spec
import Mathlib.Data.Nat.Find

/-! Independent checks on the challenge. This module does not import the proof. -/
namespace SquareChallenge.Review

def line (s : Bits) (i : Fin s.length) : Point := (i.val, 0)

theorem legal_line (s : Bits) : legal s (line s) := by
  constructor
  · intro i j h
    simp [line] at h
    exact Fin.ext h
  intro i j h
  simp only [line, distance]
  omega

/-- No input makes the requirement on all qualifying answers vacuous.
    The set of placements can be infinite, but the score has a finite range. -/
theorem attainable (s : Bits) :
    ∃ p, legal s p ∧ ∀ r : Request, approximates s p r := by
  classical
  let h := (Finset.univ : Finset (Fin s.length)).filter fun i => s.get i = 1
  let cap := (h ×ˢ h).card
  have bounded (p : Fin s.length → Point) : contacts s p ≤ cap :=
    Finset.card_filter_le _ _
  let attained := fun n => ∃ p, legal s p ∧ contacts s p = n
  have a : attained (contacts s (line s)) := ⟨_, legal_line s, rfl⟩
  obtain ⟨p, hp, e⟩ := Nat.findGreatest_spec (bounded _) a
  refine ⟨p, hp, ?_⟩
  intro r q hq
  have le : contacts s q ≤ contacts s p := by
    rw [e]
    exact Nat.le_findGreatest (bounded q) (show attained _ from ⟨q, hq, rfl⟩)
  have nn : (0 : ℚ) ≤ contacts s p := Nat.cast_nonneg _
  exact le_trans (Nat.cast_le.mpr le) (le_mul_of_one_le_left nn r.property.le)

def turn (i : Fin 4) : Point :=
  if i.val = 0 then (-2, 3) else if i.val = 1 then (-1, 3)
  else if i.val = 2 then (-1, 4) else (-2, 4)

theorem legal_turn : legal [1,1,1,1] turn := by
  unfold legal Function.Injective
  decide

-- One non-backbone contact between the two ends. Labels on the two
-- middle sites contribute nothing to this particular walk.
example : contacts [1,1,1,1] turn = 1 := by decide
example : contacts [1,0,0,1] turn = 1 := by decide
example : contacts [1,1,1,0] turn = 0 := by decide
example : contacts [1,1] (line _) = 0 := by decide
example : steps [1,1,1,1] turn = [0,0,0, 0,1,0, 0,0,1] := by decide
example : direction (0,1) (0,0) = [0,1,1] := by decide
example : steps [] (line _) = [] := by decide
example : steps [1] (line _) = [] := by decide

-- Repeated sites and diagonal moves are forbidden.
example : ¬ legal [1,0,1] (fun i => if i.val = 1 then (1,0) else (0,0)) := by
  unfold legal Function.Injective
  decide
example : ¬ legal [1,1] (fun i => if i.val = 0 then (0,0) else (1,1)) := by
  unfold legal Function.Injective
  decide

theorem zero_fails (r : Request) : ¬ approximates [1,1,1,1] (line _) r := by
  intro h
  have e := h turn legal_turn
  rw [show contacts [1,1,1,1] turn = 1 by decide,
      show contacts [1,1,1,1] (line _) = 0 by decide] at e
  simp at e
  exact (not_le.mpr zero_lt_one) e

theorem zero_optimum {s : Bits} (h : ∀ q, legal s q → contacts s q = 0)
    {p : Fin s.length → Point} (hp : legal s p) (r : Request) : approximates s p r := by
  intro q hq
  rw [h q hq, h p hp]
  simp

theorem bits_per_walk (s : Bits) (p : Fin s.length → Point) :
    (steps s p).length = (s.length - 1) * 3 := by
  have three (x y : Point) : (direction x y).length = 3 := by
    unfold direction
    split <;> rfl
  simp [steps, List.length_flatten, List.map_ofFn, Function.comp_def, three,
    List.ofFn_const]

#print axioms attainable
#print axioms zero_fails

end SquareChallenge.Review
