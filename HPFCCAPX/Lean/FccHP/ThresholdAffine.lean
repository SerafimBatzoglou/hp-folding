module

public import FccHP.ThresholdBudget

/-! Interpolate between rational breakpoints with an explicit inverse. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

variable {a b c d u v : ℚ}

def line (a b c d x : ℚ) := c + (x-a)*((d-c)/(b-a))

theorem line_strict (h : a < b) (g : c < d) : StrictMono (line a b c d) := by
  intro x y p
  have slope := div_pos (sub_pos.mpr g) (sub_pos.mpr h)
  exact add_lt_add_right (mul_lt_mul_of_pos_right (sub_lt_sub_right p a) slope) _

theorem lower (a b c d : ℚ) : line a b c d a = c := by simp [line]

theorem upper (h : a < b) (c d : ℚ) : line a b c d b = d := by
  unfold line
  have e := (sub_pos.mpr h).ne'
  field_simp
  ring

theorem within (h : a < b) (g : c < d) (p : a < u) (q : u ≤ b) :
    c < line a b c d u ∧ line a b c d u ≤ d := by
  have f := line_strict h g
  exact ⟨(lower a b c d).symm.trans_lt (f p),(f.monotone q).trans_eq (upper h c d)⟩

theorem inverse (h : a < b) (g : c < d) (u : ℚ) :
    line c d a b (line a b c d u) = u := by
  have e := (sub_pos.mpr h).ne'
  have f := (sub_pos.mpr g).ne'
  unfold line
  field_simp
  ring
end FccHP.Threshold
