module

public import FccHP.ThresholdMap

/-! Source excess breakpoints b, 1, 1/2, ... and target excess breakpoints twice the first tolerance, then the tolerances. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

theorem small_anti : StrictAnti small := by
  intro i j h
  unfold small
  exact one_div_lt_one_div_of_lt (by positivity) (pow_lt_pow_right₀ (by norm_num) h)

def src (b : ℕ) (h : 2 ≤ b) : Ladder where
  edge
    | 0 => b
    | l+1 => small l
  pos
    | 0 => by change (0:ℚ) < b; exact_mod_cast (show 0 < b by omega)
    | l+1 => small_pos l
  down := by
    apply strictAnti_nat_of_succ_lt
    intro l
    cases l with
    | zero =>
      change small 0 < b
      simp [small]
      omega
    | succ l => exact small_anti (Nat.lt_succ_self _)
  bound _ := le_refl _

def dst (b : ℕ) : Ladder where
  edge
    | 0 => 2*small (precision b 0)
    | l+1 => small (precision b l)
  pos
    | 0 => mul_pos (by norm_num) (small_pos _)
    | l+1 => small_pos _
  down := by
    apply strictAnti_nat_of_succ_lt
    intro l
    cases l with
    | zero =>
      change small (precision b 0) < 2*small (precision b 0)
      linarith [small_pos (precision b 0)]
    | succ l => exact small_anti ((precision_inc b) (Nat.lt_succ_self _))
  bound l := small_anti.antitone ((precision_inc b).id_le l)

variable (b : ℕ) (h : 2 ≤ b)

def forward (R : ℚ) := 1 + (src b h).convert (dst b) (R-1)
def backward (R : ℚ) := 1 + (dst b).convert (src b h) (R-1)

theorem forward_back (p : 1 < R) : backward b h (forward b h R) = R := by
  simp only [forward,backward,add_sub_cancel_left,Ladder.back _ _ (sub_pos.mpr p)]
  ring

theorem back_forward (p : 1 < R) : forward b h (backward b h R) = R := by
  simp only [forward,backward,add_sub_cancel_left,Ladder.back _ _ (sub_pos.mpr p)]
  ring
end FccHP.Threshold
