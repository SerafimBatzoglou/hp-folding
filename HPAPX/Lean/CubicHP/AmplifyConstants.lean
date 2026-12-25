module

public import CubicHP.CircuitReduction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-! The quantitative targets for the three constituent reductions.
    This checks the numerical composition independently of their construction. -/
@[expose] public section
namespace CubicHP.Amplify

def compression := 100 * Constraint.factor 10
def threshold := 131072 * compression
def stretch (D : ℕ) := 24*D^3 * 18 * 65536 * compression
def horizon (D : ℕ) := 2*stretch D+1

theorem probability_bound {x y : ℚ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (moments : (x/256)^2 ≤ y*(9*x+x^2)) (small : 131072*y < 1) :
    x ≤ 18*65536*y := by
  rcases eq_or_lt_of_le x0 with h|h
  · rw [← h]
    positivity
  have bound : x ≤ 65536*y*(9+x) := by
    apply le_of_mul_le_mul_right _ h
    linarith
  linarith [mul_lt_mul_of_pos_right small h]

theorem compose_errors (D : ℕ) {x y z w : ℚ} (x0 : 0 ≤ x) (y0 : 0 ≤ y)
    (z0 : 0 ≤ z)
    (normal : w ≤ (24*(D:ℚ)^3)*x)
    (power : ((horizon D : ℚ)*x/256)^2 ≤ y*(9*((horizon D : ℚ)*x)+((horizon D : ℚ)*x)^2))
    (reduce : y ≤ (compression:ℚ)*z) (small : (threshold:ℚ)*z < 1) :
    2*w ≤ z := by
  have low : 131072*y < 1 := by
    rw [threshold,Nat.cast_mul,Nat.cast_ofNat,mul_assoc] at small
    exact (mul_le_mul_of_nonneg_left reduce (by norm_num : (0:ℚ) ≤ 131072)).trans_lt small
  have h := probability_bound (mul_nonneg (Nat.cast_nonneg _) x0) y0 power low
  have a := h.trans (mul_le_mul_of_nonneg_left reduce (by norm_num))
  have le : 2*(24*(D:ℚ)^3)*(18*65536*((compression:ℚ)*z)) ≤ (horizon D : ℚ)*z := by
    unfold horizon stretch
    push_cast
    linarith
  apply le_of_mul_le_mul_left _ (show (0:ℚ) < horizon D by unfold horizon; positivity)
  calc
    _ ≤ (horizon D : ℚ)*(2*((24*(D:ℚ)^3)*x)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left normal (by norm_num)) (by positivity)
    _ = 2*(24*(D:ℚ)^3)*((horizon D : ℚ)*x) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left a (by positivity : (0:ℚ) ≤ 2*(24*(D:ℚ)^3))).trans le

end CubicHP.Amplify
