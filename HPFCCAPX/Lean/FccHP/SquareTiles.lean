module

public import FccHP.FullTile
public import Mathlib.Data.Nat.Sqrt

/-! An array of g locations, each with seven consecutive lanes.
Allow any square strictly large enough for the g locations. -/
@[expose] public section
namespace FccHP.Stack
open Seven Route
variable {g d n : ℕ} {i j : Fin g} {k : Grid.Key}

def side (g : ℕ) := Nat.sqrt g + 1

theorem side_bounds (g : ℕ) :
    0 < side g ∧ g < side g * side g ∧ side g ≤ g+1 ∧
    side g * side g ≤ g + 2*side g := by
  have l := Nat.sqrt_le g
  have r : g < (Nat.sqrt g+1)*(Nat.sqrt g+1) := Nat.lt_succ_sqrt g
  have m := Nat.sqrt_le_self g
  unfold side
  simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at r ⊢
  omega

def row (i : Fin g) : ℤ := (i.val / side g : ℕ)
def baseZ (i : Fin g) : ℤ := 7*((i.val % side g : ℕ) : ℤ)

theorem loc_bounds (i : Fin g) :
    0 ≤ row i ∧ row i < side g ∧ 0 ≤ baseZ i ∧ baseZ i + 7 ≤ 7*(side g:ℤ) := by
  have h := side_bounds g
  have := (Nat.div_lt_iff_lt_mul h.1).mpr (i.isLt.trans h.2.1)
  have := Nat.mod_lt i.val h.1
  unfold row baseZ
  have : 0 ≤ ((i.val / side g : ℕ) : ℤ) := Int.natCast_nonneg _
  have : 0 ≤ ((i.val % side g : ℕ) : ℤ) := Int.natCast_nonneg _
  omega

theorem loc_unique (h : Cell n (row i) (baseZ i) k)
    (m : Cell n (row j) (baseZ j) k) : i = j := by
  unfold Cell row baseZ at h m
  have f : i.val / side g = j.val / side g := by omega
  have e : i.val % side g = j.val % side g := by omega
  have u := Nat.mod_add_div i.val (side g)
  rw [f,e,Nat.mod_add_div] at u
  exact Fin.ext u.symm

theorem loc_index {bits p : ℕ} (pos : 0 < bits) (hp : 0 < p)
    (h : Cell (origin bits p) (row i) (baseZ i) k) :
    Index (size bits p g) (origin bits p) k := by
  have := (bounds_size pos hp g).2.2.2
  have := side_bounds g
  have := loc_bounds i
  unfold Index
  unfold Cell at h
  omega

end FccHP.Stack
