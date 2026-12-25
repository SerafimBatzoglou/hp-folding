module

public import CubicHP.TowerFamily

/-! Choose a binary field by rounding the bit width up to a power of two.
    The witness code remains polynomial in length, with the same correction radius. -/
@[expose] public section
namespace CubicHP.Tower

open Clause Constraint

def depth (d : ℕ) := Nat.clog 2 (Witness.width d)
def size (d : ℕ) := 2^(2^depth d)
def length (d : ℕ) := size d * size d

theorem sufficient (d : ℕ) : 4*d ≤ size d :=
  (Witness.lower d).trans (Nat.pow_le_pow_right (by decide)
    (Nat.le_pow_clog (by decide : 1 < 2) _))

variable {d : ℕ}
theorem small (pos : 0 < d) : size d < (8*d)^2 := by
  have bound : 2^depth d ≤ Witness.width d * 2 := by
    have hp := Witness.width_pos pos
    by_cases b : 1 < Witness.width d
    · have lo := Nat.pow_pred_clog_lt_self 2 b
      have p : 0 < depth d := Nat.clog_pos (by decide) b
      rw [← Nat.succ_pred_eq_of_pos p,Nat.pow_succ]
      exact Nat.mul_le_mul_right _ lo.le
    · rw [depth,show Witness.width d = 1 by omega]
      decide +kernel
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) bound
  rw [Nat.pow_mul] at h
  exact h.trans_lt (Nat.pow_lt_pow_left (Witness.upper pos) (by decide))

theorem quartic (pos : 0 < d) : length d < (8*d)^4 := by
  rw [show 4 = 2*2 from rfl,pow_mul, length,← pow_two]
  exact Nat.pow_lt_pow_left (small pos) (by decide)

def codec (pos : 0 < d) : Codec d (length d) :=
  letI : Fintype (ground (depth d)).E := Fintype.ofEquiv _
    (Witness.points (labeling (depth d)))
  Witness.fieldCodec (labeling (depth d)) pos (sufficient d)

def accept (pos : 0 < d) (test : Assignment d → Bool) :=
  Witness.check (codec pos) test

theorem accept_iff (pos : 0 < d) (test : Assignment d → Bool) (y : Assignment (length d)) :
    accept pos test y = true ↔ ∃ b, test b = true ∧ y = (codec pos).encode b :=
  Witness.check_iff _ (Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2))
    (Nat.pow_pos (by decide : 0 < 2))) _ _

end CubicHP.Tower
