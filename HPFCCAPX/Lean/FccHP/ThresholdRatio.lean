module

public import FccHP.ThresholdOrder

/-! A failed ratio would force the competing solution through every threshold and strictly past the approximation bound. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

namespace Mode
variable (d : Mode)

theorem move_max (r : 0 ≤ R) (p : R^i * (V:ℚ) ≤ x) (bad : ¬(y:ℚ) ≤ R*x) :
    R^(i+1) * (V:ℚ) < y := by
  rw [pow_succ',mul_assoc]
  exact (mul_le_mul_of_nonneg_left p r).trans_lt (lt_of_not_ge bad)

theorem move_min (r : 0 < R) (p : R^i * (x:ℚ) ≤ V) (bad : ¬(x:ℚ) ≤ R*y) :
    R^(i+1) * (y:ℚ) < V := by
  rw [pow_succ,mul_assoc]
  exact (mul_lt_mul_of_pos_left (lt_of_not_ge bad) (pow_pos r i)).trans_le p

theorem move (r : 0 < R) (p : d.meets R V i x) (bad : ¬d.near R x y) :
    d.meets R V (i+1) y := by
  cases d
  · exact (move_max r.le p bad).le
  exact (move_min r p bad).le

theorem last (r : 0 < R) (p : d.meets R V i x) (top : A ≤ R^(i+1)) (base : d.near A V y) :
    d.near R x y := by
  by_contra bad
  cases d
  · exact (move_max r.le p bad).not_ge
      ((show (y:ℚ) ≤ A*V from base).trans (mul_le_mul_of_nonneg_right top (Nat.cast_nonneg _)))
  exact (move_min r p bad).not_ge
    ((show (V:ℚ) ≤ A*y from base).trans (mul_le_mul_of_nonneg_right top (Nat.cast_nonneg _)))

theorem guarantee (r : 1 ≤ R) (hk : 0 < k) (top : A ≤ R^k) (base : d.near A V y)
    (first : d.meets R V 0 x)
    (recover : ∀ i < k, d.meets R V i y → d.meets R V i x) :
    d.near R x y := by
  have pos : 0 < R := zero_lt_one.trans_le r
  by_contra bad
  have p (i : ℕ) (lt : i < k) : d.meets R V i x := by
    induction i with
    | zero => exact first
    | succ i ih => exact recover _ lt (d.move pos (ih (by omega)) bad)
  exact bad (d.last pos (p (k-1) (by omega)) (by rwa [Nat.sub_add_cancel hk]) base)

end Mode
end FccHP.Threshold
