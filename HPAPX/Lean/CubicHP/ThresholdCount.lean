module

public import CubicHP.SelectAnswer
import Mathlib.Tactic.Ring.Basic

/-! An explicit threshold count handles any positive rational
    increment. The same bound works throughout a dyadic interval. -/
@[expose] public section
namespace CubicHP.Threshold

theorem bernoulli {u v : ℕ} (lt : v < u) (j : ℕ) :
    (v+j)*v^j ≤ v*u^j := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc
      _ = ((v+j)*v + v)*v^j := by ring
      _ ≤ (v+j)*(v+1)*v^j := by
        apply Nat.mul_le_mul_right
        rw [Nat.mul_add,Nat.mul_one]
        omega
      _ = ((v+j)*v^j)*(v+1) := by ring
      _ ≤ v*u^j*u := Nat.mul_le_mul ih lt
      _ = _ := by ring

def tests (A v : ℕ) := A*v+1

theorem enough {u v A J : ℕ} (pv : 0 < v) (lt : v < u) (le : tests A v ≤ J) :
    v^J*A ≤ u^J := by
  apply Nat.le_of_mul_le_mul_left _ pv
  rw [show v*(v^J*A) = A*v*v^J by ring]
  exact (Nat.mul_le_mul_right _ ((show A*v ≤ J by unfold tests at le; omega).trans
    (Nat.le_add_left J v))).trans (bernoulli lt J)

end CubicHP.Threshold
