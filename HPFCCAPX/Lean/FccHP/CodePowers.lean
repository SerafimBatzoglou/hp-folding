module

public import FccHP.LevelBound

/-! Numerical estimates for the powers of two in LOCAL_CODES.
The scale r is given as a power of two, with r at least 4096. -/
@[expose] public section
namespace FccHP.Coding
open Alphabet
variable {r s t h i : ℕ}

def Large (r : ℕ) := ∃ t : ℕ, 12 ≤ t ∧ r = 2^t

theorem two_mono (le : r ≤ t) : 2^r ≤ 2^t :=
  Nat.pow_le_pow_right (by decide) le

theorem Large.lower (big : Large r) : 4096 ≤ r := by
  obtain ⟨t,le,rfl⟩ := big
  exact two_mono le

theorem Large.square (big : Large r) : Large (r^2) := by
  obtain ⟨t,le,rfl⟩ := big
  exact ⟨t*2,by omega,(Nat.pow_mul _ _ _).symm⟩

theorem Large.grows (big : Large r) : 2*r ≤ r^2 := by
  rw [pow_two]
  exact Nat.mul_le_mul_right r (by have := big.lower; omega)

theorem Large.poly (big : Large r) : r^16 ≤ 2^r := by
  obtain ⟨t,le,rfl⟩ := big
  rw [← Nat.pow_mul]
  apply two_mono
  induction t, le using Nat.le_induction with
  | base => decide
  | succ t le ih => rw [Nat.pow_succ]; omega

theorem Large.code_loss (big : Large r) :
    (20*r*(r^8-1))*2^r ≤ 2^(2*r) := by
  rw [two_mul r,Nat.pow_add]
  apply Nat.mul_le_mul_right
  have h : 20 ≤ r^7 := (show 20 ≤ r by have := big.lower; omega).trans
    (Nat.le_self_pow (by decide) _)
  refine (Nat.mul_le_mul (Nat.mul_le_mul_right _ h) (Nat.sub_le _ _)).trans ?_
  rw [← Nat.pow_succ,← Nat.pow_add]
  exact big.poly

theorem Large.fit (big : Large r) : 2*r*(20*r+1) ≤ r^4 := by
  have lo := big.lower
  have a : 42 ≤ r^2 := by have := big.grows; omega
  calc
    _ ≤ 2*r*(21*r) := Nat.mul_le_mul_left _ (by omega)
    _ = 42*r^2 := by rw [show 42 = 2*21 by decide,pow_two]; ac_rfl
    _ ≤ r^2*r^2 := Nat.mul_le_mul_right _ a
    _ = r^4 := (Nat.pow_add r 2 2).symm

end FccHP.Coding
