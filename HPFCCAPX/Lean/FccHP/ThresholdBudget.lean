module

public import FccHP.ThresholdTransfer

/-! Choose the number of circuits by a uniform dyadic bound so that adjacent precision choices agree at the endpoints. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

def count (b l : ℕ) := (b+1)*2^(l+1)

def precision (b l : ℕ) := scale (count b l) (Compare.target 16) l

def small (l : ℕ) : ℚ := 1/2^l

theorem small_pos (l : ℕ) : 0 < small l := by unfold small; positivity

theorem count_pos (b l : ℕ) : 0 < count b l := by unfold count; positivity

theorem count_mono (b : ℕ) : Monotone (count b) := by
  intro l i h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_right h 1))

theorem precision_inc (b : ℕ) : StrictMono (precision b) := by
  intro l i h
  exact Graded.parameter_strict (count_mono b h.le) h

theorem covers (b l : ℕ) (h : 1 + small (l+1) ≤ R) :
    (b:ℚ) ≤ R ^ count b l := by
  have e : (count b l:ℚ) * small (l+1) = b+1 := by
    unfold count small
    push_cast
    field_simp
  have p := small_pos (l+1)
  have a := one_add_mul_le_pow (show -2 ≤ small (l+1) by linarith) (count b l)
  rw [e] at a
  exact (show (b:ℚ) ≤ (1 + small (l+1)) ^ count b l by linarith).trans
    (pow_le_pow_left₀ (by linarith) h _)

namespace Problem
variable {P : Problem X} {b l : ℕ} {lengths gates : Fin (count b l) → ℕ}
  (D : P.Plan R lengths gates)

include D in
theorem Plan.reduce (h : 1 + small (l+1) ≤ R) (base : P.Good b P.initial)
    (pos : ∀ i, 0 < lengths i) :
    P.Reduction R (precision b l) (bound lengths gates (Compare.target 16) l) := by
  have r : 1 ≤ R := by linarith [small_pos (l+1)]
  exact D.project r (count_pos b l) (covers b l h) base (circuit_word D.C (count_pos b l) pos l)

end Problem
end FccHP.Threshold
