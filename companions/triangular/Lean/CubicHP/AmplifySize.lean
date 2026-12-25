module

public import CubicHP.AmplifyLoss

/-! The exact iteration count gives polynomial row and variable counts
    for any fixed growth constant, including the zero-round singleton case. -/
@[expose] public section
namespace CubicHP.Amplify
namespace Amplifier
variable {R C : ℕ} (A : Amplifier R C) (P : Problem)

theorem iterations : 2^rounds P ≤ 2*P.rows := by
  by_cases h : 1 < P.rows
  · have hp : 0 < rounds P := Nat.clog_pos (by decide) h
    rw [← Nat.succ_pred_eq_of_pos hp,Nat.pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_pred_clog_lt_self 2 h).le
  · have pos := P.pos
    rw [rounds,show P.rows = 1 by omega]
    decide +kernel

theorem polynomial (C : ℕ) : C^rounds P ≤ (2*P.rows)^C := by
  have e : C ≤ 2^C := Nat.lt_two_pow_self.le
  have cmp := Nat.pow_le_pow_left e (rounds P)
  rw [← Nat.pow_mul,Nat.mul_comm,Nat.pow_mul] at cmp
  exact cmp.trans (Nat.pow_le_pow_left (iterations P) _)

theorem row_bound : (A.amplify P).out.rows ≤ (2*P.rows)^C * P.rows :=
  (A.count P _).trans (Nat.mul_le_mul_right _ (polynomial P C))

theorem variable_bound : (A.amplify P).out.vars ≤ P.vars + (2*P.rows)^C * P.rows := by
  unfold amplify
  have h := polynomial P C
  cases e : rounds P with
  | zero => exact Nat.le_add_right _ _
  | succ i =>
    rw [e] at h
    exact ((A.bound P i).trans (Nat.mul_le_mul_right _ h)).trans (Nat.le_add_left ..)

end Amplifier

end CubicHP.Amplify
