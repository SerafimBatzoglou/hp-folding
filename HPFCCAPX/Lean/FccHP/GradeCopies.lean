module

public import FccHP.GradeBands

/-! Use a sum instead of a maximum for the budget and round
up by one copy even at exact divisibility. -/
@[expose] public section
namespace FccHP.Graded
open Coding
variable {J r Z : ℕ} {m size : Fin J → ℕ}

def budget (r : ℕ) (size : Fin J → ℕ) :=
  2^(2*r) + ∑ i, weightDen r i.val * size i

def copies (r : ℕ) (size : Fin J → ℕ) (i : Fin J) :=
  budget r size / (weightDen r i.val * size i) + 1

def mass (r : ℕ) (size : Fin J → ℕ) (i : Fin J) := copies r size i * size i

theorem copy_count (r : ℕ) (size : Fin J → ℕ) (i : Fin J) :
    0 < copies r size i ∧ copies r size i ≤ budget r size + 1 := by
  unfold copies
  exact ⟨Nat.succ_pos _,Nat.add_le_add_right (Nat.div_le_self _ _) _⟩

theorem rounded {z d : ℕ} (pos : 0 < d) (le : d ≤ z) :
    z ≤ (z/d+1)*d ∧ (z/d+1)*d ≤ 2*z := by
  have h := Nat.div_mul_le_self z d
  have l := Nat.mod_lt z pos
  have e := Nat.mod_add_div z d
  rw [mul_comm d] at e
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem mass_interval (big : Large r) (pos : ∀ i, 0 < size i) (i : Fin J) :
    budget r size ≤ weightDen r i.val * mass r size i ∧
      weightDen r i.val * mass r size i ≤ 2*budget r size := by
  have l : weightDen r i.val * size i ≤ budget r size := by
    apply le_trans _ (Nat.le_add_left _ _)
    exact Finset.single_le_sum (f := fun j : Fin J => weightDen r j.val * size j)
      (fun j _ => Nat.zero_le _) (Finset.mem_univ i)
  unfold mass
  rw [← mul_assoc,mul_comm (weightDen r i.val),mul_assoc]
  exact rounded (Nat.mul_pos (Nat.pow_pos (rpos big)) (pos i)) l

theorem budget_linear (big : Large r) (size : Fin J → ℕ) :
    budget r size ≤ 2^(2*r) + weightDen r J * ∑ i, size i := by
  rw [budget,Finset.mul_sum]
  apply Nat.add_le_add_left
  apply Finset.sum_le_sum
  intro i _
  exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (rpos big)
    (exponent_mono.monotone i.isLt.le))

end FccHP.Graded
