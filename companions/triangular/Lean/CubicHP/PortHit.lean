module

public import CubicHP.PortVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! The second moment and the Cauchy bound for a rejection experiment with a uniform length. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode
namespace Graph
variable {V A : Type} [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]
  (G : Graph V A) (m : V × A → ℚ)

theorem second_moment (mix : G.Mixing) (bin : ∀ e, m e ^ 2 = m e)
    (sym : ∀ e, m (G.turn e) = m e) (n : ℕ) :
    mean (G.second m n) ≤ 9*(n * mean (density m)) + (n * mean (density m))^2 := by
  induction n with
  | zero => simp [mean]
  | succ n ih =>
    rw [moment_step _ _ bin sym]
    push_cast
    linarith [G.covariance m mix bin n, sq_nonneg (mean (density m))]

end Graph

open Mix LongCode
variable {X : Type} [Fintype X]

theorem cauchy (f g : X → ℚ) :
    (mean fun x => f x * g x)^2 ≤ (mean fun x => f x ^ 2) * (mean fun x => g x ^ 2) := by
  unfold mean
  rw [div_pow,div_mul_div_comm,← sq (Fintype.card X:ℚ)]
  exact div_le_div_of_nonneg_right (Finset.sum_mul_sq_le_sq_mul_sq _ f g) (sq_nonneg _)

namespace Graph
variable {V A : Type} [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]
  (G : Graph V A) (m : V × A → ℚ)

abbrev Trial (V A : Type) (n : ℕ) := V × Tape A n × Fin n

def marks {n : ℕ} (w : Trial V A n) := G.tally m n w.1 w.2.1

theorem hit {n : ℕ} [NeZero n] (mix : G.Mixing)
    (bin : ∀ e, m e ^ 2 = m e) (sym : ∀ e, m (G.turn e) = m e)
    (reject : Trial V A n → ℚ) (indicator : ∀ w, reject w ^ 2 = reject w)
    (lower : n * mean (density m) / 256 ≤ mean (fun w => reject w * G.marks m w)) :
    (n*mean (density m)/256)^2 ≤ mean reject * (9*(n*mean (density m))+(n*mean (density m))^2) := by
  have nn : 0 ≤ mean (density m) :=
    le_avg fun v => le_avg fun a => (sq_nonneg _).trans_eq (bin (v,a))
  have z : 0 ≤ mean reject := le_avg fun w => (sq_nonneg _).trans_eq (indicator w)
  have h := cauchy reject (G.marks m)
  simp only [indicator] at h
  have eq : (mean fun w : Trial V A n => G.marks m w ^ 2) = mean (G.second m n) := by
    simp only [Trial,marks,mean_pair,mean_const]
    rfl
  rw [eq] at h
  have pos : 0 ≤ (n:ℚ)*mean (density m)/256 := by positivity
  exact ((sq_le_sq₀ pos (pos.trans lower)).mpr lower).trans
    (h.trans (mul_le_mul_of_nonneg_left (G.second_moment m mix bin sym n) z))

end Graph

end CubicHP.PortWalk
