module

public import FccHP.ValuationCompare
public import FccHP.ThresholdMain

/-! Round only the threshold, up for maximization and down for minimization. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

def threshold : Mode → ℚ → ℕ → ℕ → ℕ
  | .maximize, R, V, i => ⌈R^i * (V:ℚ)⌉₊
  | .minimize, R, V, i => ⌊(V:ℚ) / R^i⌋₊

theorem threshold_ok (d : Mode) (r : 1 < R) (V i x : ℕ) :
    d.dominates x (threshold d R V i) ↔ d.meets R V i x := by
  have p : 0 < R^i := pow_pos (zero_lt_one.trans r) _
  cases d with
  | maximize => exact Nat.ceil_le
  | minimize =>
    change x ≤ ⌊(V:ℚ) / R^i⌋₊ ↔ R^i * x ≤ V
    rw [Nat.le_floor_iff (div_nonneg (Nat.cast_nonneg V) p.le),le_div_iff₀ p,mul_comm (x:ℚ)]
end FccHP.Valuation
