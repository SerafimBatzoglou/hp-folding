module

public import FccHP.VerifierRecovery

/-! Cross-multiplied ratio and threshold comparisons also cover zero objective values. -/
@[expose] public section
namespace FccHP.Threshold
open Verifier Protect
variable {X : Type} {k n i j x y z V : ℕ} {R A : ℚ}

inductive Mode where
  | maximize
  | minimize

namespace Mode

def dominates : Mode → ℕ → ℕ → Prop
  | .maximize, x, y => y ≤ x
  | .minimize, x, y => x ≤ y

instance (d : Mode) (x y : ℕ) : Decidable (d.dominates x y) := by
  cases d <;> unfold dominates <;> infer_instance

def near : Mode → ℚ → ℕ → ℕ → Prop
  | .maximize, R, x, y => (y:ℚ) ≤ R*x
  | .minimize, R, x, y => (x:ℚ) ≤ R*y

def meets : Mode → ℚ → ℕ → ℕ → ℕ → Prop
  | .maximize, R, V, i, x => R^i * (V:ℚ) ≤ x
  | .minimize, R, V, i, x => R^i * (x:ℚ) ≤ V

instance (d : Mode) (R : ℚ) (V i x : ℕ) : Decidable (d.meets R V i x) := by
  cases d <;> unfold meets <;> infer_instance

variable (d : Mode)

theorem refl (x : ℕ) : d.dominates x x := by cases d <;> exact le_rfl
theorem trans (p : d.dominates x y) (q : d.dominates y z) : d.dominates x z := by
  cases d
  · exact Nat.le_trans q p
  exact Nat.le_trans p q

theorem total (p : ¬ d.dominates x y) : d.dominates y x := by
  cases d <;> exact Nat.le_of_not_ge p

theorem start (R : ℚ) (V : ℕ) : d.meets R V 0 V := by cases d <;> simp [meets]

theorem fall (r : 1 ≤ R) (h : d.meets R V i x) (p : j ≤ i) : d.meets R V j x := by
  cases d <;> unfold meets at *
  · exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r p) (Nat.cast_nonneg _)).trans h
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ r p) (Nat.cast_nonneg _)).trans h

theorem improve (r : 0 ≤ R) (h : d.meets R V i x) (p : d.dominates y x) :
    d.meets R V i y := by
  cases d <;> unfold meets at * <;> unfold dominates at *
  · exact h.trans (by exact_mod_cast p)
  exact (mul_le_mul_of_nonneg_left (by exact_mod_cast p : (y:ℚ) ≤ x) (pow_nonneg r i)).trans h

end Mode
end FccHP.Threshold
