module

public import FccHP.GraphTapeAmplify

/-! The exact number of ceiling halvings needed to reach at most one is the ceiling binary logarithm. -/
@[expose] public section
namespace FccHP.Halve
open Orbit Series Scan NPComplete.CookLevin
open Format (Data unaries)
variable {n m k i : ℕ}

def half (n : ℕ) := (n+1)/2

def left (n : ℕ) : ℕ → ℕ
  | 0 => n
  | i+1 => half (left n i)

theorem small (n i : ℕ) : left n i ≤ n := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => rw [left,half]; omega

theorem rank (n : ℕ) (e : i ≤ Nat.clog 2 n) :
    Nat.clog 2 (left n i)+i = Nat.clog 2 n := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g := ih (by omega)
    have a : 1 < left n i := by
      by_contra! f
      rw [Nat.clog_of_right_le_one f] at g
      omega
    have z := Nat.clog_of_one_lt (by decide : 1 < 2) a
    rw [show left n i+2-1 = left n i+1 by omega] at z
    rw [left,half]
    omega

theorem test (n : ℕ) (e : i ≤ Nat.clog 2 n) :
    i < Nat.clog 2 n ↔ 1 < left n i := by
  have g := rank n e
  by_cases p : 1 < left n i
  · have := Nat.clog_pos (by decide : 1 < 2) p
    exact iff_of_true (by omega) p
  rw [Nat.clog_of_right_le_one (by omega : left n i ≤ 1)] at g
  exact iff_of_false (by omega) p

theorem bound (n : ℕ) : Nat.clog 2 n ≤ n := by
  apply Nat.clog_le_of_le_pow
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ]
    have : 0 < 2^n := Nat.pow_pos (by decide)
    omega
end FccHP.Halve
