module

public import HP3D.StripBurstPull

/-! Sparse deposits of raw fees into one row each. Even duplicate keys preserve both obligations. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Burst.Lane
open HP3D.Wide

def point (a : ℕ) (p : Bool) (j : ℕ) (r : ℤ) :=
  (r + 786432 - 1200*a).toNat <<< (21*slot a p j)

def stack (v w : ℕ) := v ||| w

variable {v w j a : ℕ} {p : Bool} {r : ℤ}

theorem digit_or (k i x y : ℕ) :
    digit k (x ||| y) i = digit k x i ||| digit k y i := by
  simp only [digit,Wide.base,Nat.shiftRight_or_distrib,Nat.or_mod_two_pow]

theorem stacked (v w : ℕ) : Contains (stack v w) v ∧ Contains (stack v w) w := by
  constructor <;> apply includes <;> intro i _ <;> rw [stack,digit_or]
  · exact Nat.left_le_or
  · exact Nat.right_le_or

/-- Only the range used for active offers is needed. -/
def Range (r : ℤ) := -100000 ≤ r ∧ r ≤ 100000

theorem pointed (p : Bool) (l : a < 24) (h : j < 175) (g : Range r) :
    due (point a p j r) a p j r := by
  refine ⟨l,h,?_⟩
  have t : (r+786432-1200*a).toNat < Wide.base 20 := by
    change _ < 2097152
    unfold Range at g
    omega
  rw [point,digit]
  change Claims (((r+786432-1200*a).toNat <<< (21*slot a p j)) >>> (21*slot a p j)
    % Wide.base 20) a r
  rw [Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,Nat.mul_div_cancel _ (Nat.two_pow_pos _),
    Nat.mod_eq_of_lt t]
  unfold Claims
  unfold Range at g
  omega

end Burst.Lane

end Detour.Library
end HP3D.Profile.Runs.Strip
