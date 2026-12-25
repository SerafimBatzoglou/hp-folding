module

public import SquareHP.ThresholdTransfer
public import CubicHP.RationalLoss

/-! The target ratio and its inverse are the companion source's
    rational order isomorphism. Its argument concerns objective
    values, and applies unchanged to the square score. -/
@[expose] public section
namespace SquareHP.Bridge
open CubicHP.Threshold CubicHP.Ratios

def near {w : Word} (r : Factor) (f : Fold w) :=
  (optimum w : ℚ) ≤ r.val * f.score

theorem shrink {w : Word} {y : Factor} {f : Fold w} {B : ℕ}
    (pos : 0 < B) (limit : y.val ≤ 1 + 1 / (B : ℚ)) (good : near y f) :
    Approx f 1 B := by
  have le := le_trans good (mul_le_mul_of_nonneg_right limit (Nat.cast_nonneg _))
  have bp : 0 < (B : ℚ) := Nat.cast_pos.mpr pos
  have b := mul_le_mul_of_nonneg_left le bp.le
  rw [← mul_assoc,mul_add,mul_one,mul_div_cancel₀ _ bp.ne'] at b
  exact ⟨pos,by exact_mod_cast b⟩

structure Procedure (W : Type) where
  word : Word
  solve : Fold word → W

variable {W : Type} {A : ℕ} (D : Instance W)

def Works (x y : Factor) (P : Procedure W) :=
  (∀ f, D.feasible (P.solve f) = true) ∧ (∀ f, near y f → meets D x (P.solve f))

theorem precision_rule (pa : 0 < A) (q : ℕ) (x : Factor) {w : Word} (f : Fold w) (y : W)
    (seed : D.ratio A 1 y)
    (good : near (ratioIso q 36 pa x) f)
    (rule : Approx f 1 (2 ^ parameter q 36 (tests A (precision A x))) →
      D.ratio (precision A x + 1) (precision A x) y) : meets D x y := by
  by_cases z : ⌊coord A x⌋₊ = 0
  · exact widen D (by decide) (by simpa using large x z) seed
  have p : 0 < precision A x := Nat.succ_pos _
  apply widen D p _ (rule (shrink (Nat.pow_pos (by decide)) (allowed pa q 36 x z) good))
  rw [Nat.cast_add,Nat.cast_one,add_div,div_self (Nat.cast_ne_zero.mpr p.ne')]
  exact requested pa x

end SquareHP.Bridge
