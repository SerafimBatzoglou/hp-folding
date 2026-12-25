module

public import CubicHP.FixedSeed
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A balanced spectral estimate implies a lower bound on the energy
    lost by an indicator, with either side of the cut as the smaller set. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]

def mark (S : Finset V) (x : V) : ℚ := if x ∈ S then 1 else 0

theorem mark_sum (S : Finset V) : ∑ x, mark S x = (S.card : ℚ) := by
  simp [mark]

theorem mark_energy (S : Finset V) : energy (mark S) = (S.card : ℚ) := by
  simp [energy,mark]

theorem product_lower {k s n : ℚ} (kp : 0 ≤ k) (a : k ≤ s) (b : k+s ≤ n) :
    k*n ≤ 2*s*(n-s) := by
  rcases le_total (2*s) n with h|h
  · nlinarith [mul_nonneg (sub_nonneg.mpr h) (kp.trans a),
      mul_nonneg (sub_nonneg.mpr a) (show 0 ≤ n by linarith)]
  · have e : 0 ≤ n-s := by linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr h) e,
      mul_nonneg (show 0 ≤ n-s-k by linarith) (show 0 ≤ n by linarith)]

variable [Nonempty V]

theorem centered_lower (S : Finset V) {k : ℕ} (a : k ≤ S.card)
    (b : k+S.card ≤ Fintype.card V) : (k:ℚ) ≤ 2 * energy (center (mark S)) := by
  have prod := product_lower (Nat.cast_nonneg k : (0:ℚ) ≤ k)
    (Nat.cast_le.mpr a) (n := Fintype.card V) (by exact_mod_cast b)
  have eq := sum_mean (mark S)
  rw [mark_sum] at eq
  rw [variance,mark_energy]
  apply le_of_mul_le_mul_right _ (size_pos V)
  refine prod.trans_eq ?_
  conv_lhs => rw [← eq]
  conv_rhs => rw [← eq]
  ring

omit [DecidableEq V] in
theorem loss (G : Moves V A) [Nonempty A] (mixes : Shrinks G (1/16)) (f : V → ℚ) :
    (15/16) * energy (center f) ≤ energy f - energy (walk G f) := by
  have h := mixes _ (centered f)
  rw [walk_center,variance,show mean (walk G f) = mean f by rw [mean,mass]; rfl] at h
  linarith [variance f]

end CubicHP.Mix
