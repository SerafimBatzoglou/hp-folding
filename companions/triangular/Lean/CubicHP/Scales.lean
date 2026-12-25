module

public import CubicHP.Exponential

/-! Level j+1 expands into level j. Parameter index zero corresponds
    to the manuscript's r₁. -/
@[expose] public section
namespace CubicHP.Code

def scale (r : ℕ) : ℕ → ℕ
  | 0 => r
  | i+1 => scale r i ^ 2

def bits (r i : ℕ) := scale r i ^ 4
def ports (r i : ℕ) := 2^(2*scale r i)
def rate (r i : ℕ) := 2^scale r i

def span (r : ℕ) : ℕ → ℕ
  | 0 => 1
  | i+1 => ports r i * span r i

def radius (r : ℕ) : ℕ → ℕ
  | 0 => 2000*K (r^4)
  | i+1 => 2^(5*scale r i)

variable {r : ℕ}

theorem scale_le (r i : ℕ) : r ≤ scale r i := by
  induction i with
  | zero => exact le_rfl
  | succ i ih => exact ih.trans (Nat.le_pow (b := 2) (by decide))

theorem scale_jump (h : 4096 ≤ r) (i : ℕ) : 3*scale r i ≤ scale r (i+1) := by
  have := h.trans (scale_le r i)
  rw [scale,Nat.pow_two]
  exact Nat.mul_le_mul_right _ (by omega)

theorem rate_jump (h : 4096 ≤ r) (i : ℕ) : 2*rate r i ≤ rate r (i+1) := by
  have := scale_jump h i
  have := h.trans (scale_le r i)
  unfold rate
  rw [Nat.mul_comm,← Nat.pow_succ]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem span_bound (h : 4096 ≤ r) (i : ℕ) : span r (i+1) ≤ 2^(3*scale r i) := by
  induction i with
  | zero =>
    rw [span,span,ports,Nat.mul_one]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  | succ i ih =>
    rw [span,ports]
    refine (Nat.mul_le_mul_left _ ih).trans ?_
    rw [← Nat.pow_add]
    have := scale_jump h i
    exact Nat.pow_le_pow_right (by decide) (by omega)

theorem span_pos (r i : ℕ) : 0 < span r i := by
  induction i with
  | zero => exact Nat.one_pos
  | succ i ih => exact Nat.mul_pos (Nat.pow_pos (by decide : 0 < 2)) ih

theorem span_min (r i : ℕ) : 2^(2*r) ≤ span r (i+1) := by
  rw [span,ports]
  exact (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left 2 (scale_le r i))).trans
    (Nat.le_mul_of_pos_right _ (span_pos _ _))

theorem bits_step (r i : ℕ) : bits r (i+1) = scale r i ^ 8 := by
  rw [bits,scale,← Nat.pow_mul]

end CubicHP.Code
