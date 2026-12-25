module

public import CubicHP.RatioIso
import Mathlib.Tactic.Linarith

/-! Set the ordinate at each positive integer to the reciprocal of the
    target slack proved for the next source threshold denominator. -/
@[expose] public section
namespace CubicHP.Ratios
variable {A : ℕ} (pa : 0 < A)

open Threshold

def levels (q Δ A : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => 2 ^ parameter q Δ (tests A (i+2))

theorem levels_inc (q Δ : ℕ) (pa : 0 < A) : StrictMono (levels q Δ A) := by
  apply strictMono_nat_of_lt_succ
  intro n
  cases n with
  | zero => exact Nat.pow_pos (by decide : 0 < 2)
  | succ i =>
    simp only [levels,parameter,exponent,tests]
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    apply Nat.pow_lt_pow_right (by decide : 1 < 2)
    have : A*(i+2) < A*(i+1+2) := Nat.mul_lt_mul_of_pos_left (by omega) pa
    omega

def ratioIso (q Δ : ℕ) (pa : 0 < A) : Factor ≃o Factor :=
  iso pa (levels_inc q Δ pa) rfl

def precision (A : ℕ) (x : Factor) : ℕ := ⌊coord A x⌋₊ + 1

include pa in
theorem requested (x : Factor) :
    (1:ℚ) + 1 / precision A x ≤ x.val := by
  have small : (1:ℚ) ≤ A := by exact_mod_cast pa
  have pos := sub_pos.mpr x.property
  have cmp : (A:ℚ) / (x.val-1) < precision A x := by
    rw [precision,Nat.cast_add,Nat.cast_one]
    exact Nat.lt_floor_add_one _
  have lt := (div_lt_iff₀ pos).mp cmp
  have key : (1:ℚ) / precision A x < x.val-1 := by
    apply (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.succ_pos _))).mpr
    rw [mul_comm]
    exact small.trans_lt lt
  linarith

theorem large (x : Factor) (z : ⌊coord A x⌋₊ = 0) : (A:ℚ) ≤ x.val := by
  have lt := Nat.lt_floor_add_one (coord A x)
  rw [z,Nat.cast_zero,zero_add,coord] at lt
  have := (div_lt_one (sub_pos.mpr x.property)).mp lt
  linarith

include pa in
theorem allowed (q Δ : ℕ) (x : Factor) (nz : ⌊coord A x⌋₊ ≠ 0) :
    (ratioIso q Δ pa x).val ≤ 1 + 1 / ((2 ^ parameter q Δ (tests A (precision A x)) : ℕ) : ℚ) := by
  have lo := (interval (levels_inc q Δ pa) (coord_pos pa x).le).1
  have eq : levels q Δ A ⌊coord A x⌋₊ = 2 ^ parameter q Δ (tests A (precision A x)) := by
    unfold precision
    cases t : ⌊coord A x⌋₊ with
    | zero => contradiction
    | succ i => rfl
  rw [eq] at lo
  exact add_le_add_right (one_div_le_one_div_of_le
    (Nat.cast_pos.mpr (Nat.pow_pos (by decide : 0 < 2))) lo) _

end CubicHP.Ratios
