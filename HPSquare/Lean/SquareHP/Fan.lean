module

public import SquareHP.Excursion

/-! The five paths are separated level by level. At the first fan only
    the two outer lanes move. At the second only the inner lanes move. -/
@[expose] public section
namespace SquareHP.Draw
open Climb

def wide (d : ℕ) (i : ℤ) := (d:ℤ)*(8*i)
def half (d : ℕ) (i : ℤ) := if i = -2 ∨ i = 2 then wide d i else i

def channel (q d : ℕ) (i : ℤ) (p : Site) :=
  if p.2 < 20 ∨ 4*(q:ℤ)-10 ≤ p.2 then Between i (half d i) p.1
  else if p.2 < q ∨ 3*(q:ℤ) ≤ p.2 then Between (half d i) (wide d i) p.1
  else wide d i ≤ p.1 ∧ p.1 ≤ wide d i + d

theorem lanes {i : ℤ} (a : -2 ≤ i) (b : i ≤ 2) :
    i = -2 ∨ i = -1 ∨ i = 0 ∨ i = 1 ∨ i = 2 := by omega

theorem fan_values {d : ℕ} {i : ℤ} (a : -2 ≤ i) (b : i ≤ 2) :
    (i = -2 ∧ half d i = -16*(d:ℤ) ∧ wide d i = -16*(d:ℤ)) ∨
    (i = -1 ∧ half d i = -1 ∧ wide d i = -8*(d:ℤ)) ∨
    (i = 0 ∧ half d i = 0 ∧ wide d i = 0) ∨
    (i = 1 ∧ half d i = 1 ∧ wide d i = 8*(d:ℤ)) ∨
    (i = 2 ∧ half d i = 16*(d:ℤ) ∧ wide d i = 16*(d:ℤ)) := by
  rcases lanes a b with rfl|rfl|rfl|rfl|rfl <;>
    simp [wide,half,mul_comm]

variable {q d : ℕ} {i j : ℤ} {p : Site}

theorem channel_width (hd : 1 ≤ d) (a : -2 ≤ i) (b : i ≤ 2) (u : channel q d i p) :
    -17*(d:ℤ) ≤ p.1 ∧ p.1 ≤ 17*(d:ℤ) := by
  have := fan_values (d := d) a b
  unfold channel Between at u
  split_ifs at u <;> omega

theorem exclusive (hd : 1 ≤ d) (a : -2 ≤ i) (b : i ≤ 2) (c : -2 ≤ j) (e : j ≤ 2)
    (u : channel q d i p) (v : channel q d j p) : i = j := by
  have := fan_values (d := d) a b
  have := fan_values (d := d) c e
  unfold channel Between at u v
  split_ifs at u v <;> omega

def overhead (d : ℕ) (i : ℤ) := (half d i-i).natAbs + (wide d i-half d i).natAbs

theorem fan_cost (hd : 1 ≤ d) (a : -2 ≤ i) (b : i ≤ 2) :
    overhead d i = (wide d i-i).natAbs ∧ overhead d i ≤ 16*d := by
  have := fan_values (d := d) a b
  unfold overhead
  omega

end SquareHP.Draw
