module

public import CubicHP.AmplifyRun
import Mathlib.Tactic.Ring.Basic

/-! Track a particular assignment through every backwards pass. The
    argument concerns the returned assignment, independently of the optimum. -/
@[expose] public section
namespace CubicHP.Amplify

theorem telescope {a b c l m n t : ℕ} (pos : 0 < m)
    (left : t*a*m ≤ b*l) (right : 2*b*n ≤ c*m) : (t*2)*a*n ≤ c*l := by
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = (t*a*m)*(2*n) := by ring
    _ ≤ (b*l)*(2*n) := Nat.mul_le_mul_right _ left
    _ = (2*b*n)*l := by ring
    _ ≤ (c*m)*l := Nat.mul_le_mul_right _ right
    _ = _ := by ring

namespace Amplifier
variable {R C : ℕ} (A : Amplifier R C) (P : Problem)

theorem loss (yes : P.Sat) (j : ℕ) (y : (A.run P j).out.State)
    (few : R*(A.run P j).out.errors y < (A.run P j).out.rows) :
    2^j * P.errors ((A.run P j).back y) * (A.run P j).out.rows ≤
      (A.run P j).out.errors y * P.rows := by
  induction j with
  | zero => rw [pow_zero,one_mul]; exact le_rfl
  | succ j ih =>
    let t := A.run P j
    have sat := A.perfect P yes j
    have pass := A.one_pass t.out sat y few
    rw [Nat.pow_succ]
    exact telescope t.out.pos (ih _ pass) (A.contracts t.out sat y few)

def rounds := Nat.clog 2 P.rows

def amplify := A.run P (rounds P)

theorem exact_recovery (yes : P.Sat) (y : (A.amplify P).out.State)
    (few : R*(A.amplify P).out.errors y < (A.amplify P).out.rows) :
    P.accepts ((A.amplify P).back y) := by
  rw [← Problem.exact_iff]
  let t := A.amplify P
  have low : P.rows ≤ 2^rounds P := Nat.le_pow_clog (by decide) P.rows
  have lt : t.out.errors y < t.out.rows :=
    (Nat.le_mul_of_pos_left _ A.positive).trans_lt few
  have h : 2^rounds P * P.errors (t.back y) * t.out.rows < t.out.rows * P.rows :=
    (A.loss P yes (rounds P) y few).trans_lt (Nat.mul_lt_mul_of_pos_right lt P.pos)
  rw [Nat.mul_comm t.out.rows P.rows] at h
  have impossible := (Nat.lt_of_mul_lt_mul_right h).trans_le low
  by_contra bad
  exact (not_le_of_gt impossible) (Nat.le_mul_of_pos_right _ (Nat.pos_of_ne_zero bad))

end Amplifier

end CubicHP.Amplify
