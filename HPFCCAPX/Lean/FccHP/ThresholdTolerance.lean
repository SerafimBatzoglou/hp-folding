module

public import FccHP.ThresholdBreaks

/-! The selected finite threshold family is sufficient everywhere below the baseline guarantee. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

variable (b : ℕ) (h : 2 ≤ b)

theorem above (p : 1 < R) : 1 < forward b h R := by
  exact lt_add_of_pos_right _ ((src b h).positive (dst b) (sub_pos.mpr p))

theorem below (p : 1 < R) : 1 < backward b h R := by
  exact lt_add_of_pos_right _ ((dst b).positive (src b h) (sub_pos.mpr p))

theorem increasing (p : 1 < R) (q : R < A) : forward b h R < forward b h A :=
  add_lt_add_right ((src b h).strict (dst b) (sub_pos.mpr p) (sub_lt_sub_right q 1)) 1

def level (b : ℕ) (h : 2 ≤ b) (R : ℚ) := (src b h).search (R-1) (R-1).den - 1

theorem band_limits (p : (src b h).band (R-1) i) :
    1 + small ((i-1)+1) ≤ R ∧ forward b h R - 1 ≤ 2*small (precision b (i-1)) := by
  have q := ((src b h).matching (dst b) p).2
  have z : small i < R - 1 := p.1
  rw [forward,add_sub_cancel_left]
  cases i with
  | zero =>
    exact ⟨by linarith [small_anti (Nat.lt_succ_self 0)],q⟩
  | succ l =>
    rw [Nat.succ_sub_one]
    change _ ≤ small (precision b l) at q
    exact ⟨by linarith,q.trans (by linarith [small_pos (precision b l)])⟩

theorem limits (p : 1 < R) (q : R < b) :
    1 + small (level b h R+1) ≤ R ∧ forward b h R - 1 ≤ 2*small (precision b (level b h R)) := by
  have e : R - 1 ≤ (src b h).edge 0 := by change R-1 ≤ b; linarith
  exact band_limits b h ((src b h).locate (sub_pos.mpr p) e)
end FccHP.Threshold
