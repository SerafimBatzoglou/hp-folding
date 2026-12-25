module

public import SquareHP.TokenCharge
import Mathlib.Tactic.Linarith

/-! The available flexible length absorbs the change on every lane
    with either sign. Use a common bound for the three slopes. -/
@[expose] public section
namespace SquareHP
open Strip

theorem charge_limit {Z L x y N : ℤ} (row : ℕ) (n : 1 ≤ N)
    (l : 0 ≤ L ∧ L ≤ N) (a : 0 ≤ x ∧ x ≤ 3*N) (b : 0 ≤ y ∧ y ≤ 3*N)
    (u : x % 2 = 0) (v : y % 2 = 0) :
    let t := tokenCharge Z L x row-tokenCharge Z L y row
    t % 2 = 0 ∧ -24000*N^2 ≤ t ∧ t ≤ 24000*N^2 := by
  rw [charge_diff _ _ _ _ _ u v]
  have s : 0 ≤ slope L x y row ∧ slope L x y row ≤ 8000*N := by
    unfold slope
    split_ifs <;> omega
  have m := mul_le_mul_of_nonneg_left s.2 (show 0 ≤ 3*N by omega)
  have g := mul_le_mul_of_nonneg_right (show x-y ≤ 3*N by omega) s.1
  have h := mul_le_mul_of_nonneg_right (show y-x ≤ 3*N by omega) s.1
  dsimp only
  refine ⟨?_,by linarith only [m,h],by linarith only [m,g]⟩
  rw [Int.mul_emod,show (x-y)%2 = 0 by omega,zero_mul]
  rfl

namespace Rails
def Size.labelRange (s : Size) : ℤ := ((s.m:ℤ)+1)*s.tauZ

theorem Size.J_eq (s : Size) : s.J = 100000*s.labelRange^2 := by
  unfold J labelRange
  rw [mul_pow]
  rfl

namespace Instance
variable (A : Instance) {i j : ℕ}

theorem label_range (h : i ∈ A.stock.T) :
    0 ≤ A.stock.code i ∧ A.stock.code i ≤ 3*A.s.labelRange := by
  refine ⟨(A.numeric h).lower,?_⟩
  have := A.token_iff.mp h
  have := A.s.enough
  rw [Size.labelRange,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (show ((i-A.s.m:ℕ):ℤ)+1 ≤ 3*((A.s.m:ℤ)+1) by omega)
    A.tick_pos.le

def changeIn (i j row : ℕ) :=
  tokenCharge A.s.unitZ A.s.lambdaZ (A.stock.code i) row -
  tokenCharge A.s.unitZ A.s.lambdaZ (A.stock.code j) row

theorem correction (h : i ∈ A.stock.T) (k : j ∈ A.stock.T) (row : ℕ) :
    (A.changeIn i j row)%2 = 0 ∧ -A.s.J < 2*A.changeIn i j row ∧
      2*A.changeIn i j row < A.s.J := by
  have a : A.s.tauZ ≤ A.s.labelRange := by
    unfold Size.labelRange
    exact le_mul_of_one_le_left A.tick_pos.le (by omega)
  have t := A.tick_pos
  have l : 0 ≤ A.s.lambdaZ ∧ A.s.lambdaZ ≤ A.s.labelRange := by
    unfold Size.tauZ at t a
    omega
  have := A.code_eight i
  have := A.code_eight j
  have b := charge_limit (Z := A.s.unitZ) row (by omega) l (A.label_range h) (A.label_range k)
    (by omega) (by omega)
  have pos := pow_pos (show 0 < A.s.labelRange by omega) 2
  rw [A.s.J_eq]
  unfold changeIn
  omega

end Instance
end Rails
end SquareHP
