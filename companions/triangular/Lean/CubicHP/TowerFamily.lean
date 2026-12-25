module

public import CubicHP.TowerLevels

/-! Explicit symbol maps at each scale of the graded threshold reduction.
    Each use has the image bound needed by the local geometric decoder. -/
@[expose] public section
namespace CubicHP.Tower

open Code

def logScale (a : ℕ) : ℕ → ℕ
  | 0 => a
  | i+1 => logScale a i * 2

theorem scale_eq (a i : ℕ) : 2^logScale a i = scale (2^a) i := by
  induction i with
  | zero => rfl
  | succ i ih => rw [scale,logScale,Nat.pow_mul,ih]

theorem port_width (a i : ℕ) :
    2^(logScale a i + 1) = 2*scale (2^a) i := by
  rw [Nat.pow_succ',scale_eq]

theorem input_width (a i : ℕ) :
    2^(logScale a i * 8) = bits (2^a) (i+1) := by
  rw [Nat.pow_mul,scale_eq,bits_step]

def family {a : ℕ} (big : 4096 ≤ 2^a) : Family (2^a) :=
  fun i => level _ _ (port_width a i) (input_width a i)
    (symbol_bits (big.trans (scale_le _ i)))

theorem family_ok {a : ℕ} (big : 4096 ≤ 2^a) : ImageBound (family big) :=
  fun i s le => level_ok _ _ (port_width a i) (input_width a i)
    (symbol_bits (big.trans (scale_le _ i))) s le

def labels (Q J : ℕ) : Family (Threshold.parameter Q 36 J) :=
  family (a := Threshold.exponent Q 36 J) (Threshold.ready Q 36 J).big

theorem labels_ok (Q J : ℕ) : ImageBound (labels Q J) := family_ok _

end CubicHP.Tower
