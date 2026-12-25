module

public import CubicHP.PortMoments
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Positivity

/-! Bound fluctuations of the conditional expected number of marked steps uniformly in the length. -/
@[expose] public section
namespace CubicHP.PortWalk

open Mix LongCode

namespace Graph
variable {V A : Type} [Fintype V] [Nonempty V] [Fintype A] [Nonempty A]
  (G : Graph V A) (m : V × A → ℚ)

omit [Nonempty A] in
theorem energy_avg (p : V → ℚ) :
    energy p = (Fintype.card V : ℚ) * mean (fun v => p v ^ 2) :=
  (sum_mean _).symm

theorem base_energy (bin : ∀ e, m e ^ 2 = m e) :
    energy (center (density m)) ≤ Fintype.card V * mean (density m) := by
  have p (v : V) : density m v ^ 2 ≤ density m v := by
    have h := mean_sq fun a => m (v,a)
    simp only [bin] at h
    exact h
  rw [variance,energy_avg]
  exact (sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))).trans
    (mul_le_mul_of_nonneg_left (mean_mono p) (Nat.cast_nonneg _))

omit [Nonempty V] [Nonempty A] in
theorem split_energy (p q : V → ℚ) :
    energy (center (p+q)) ≤ 4*energy (center p) + (4/3)*energy (center q) := by
  have eq : mean (p+q) = mean p + mean q := avg_add _ _
  simp only [energy,center,eq,Pi.add_apply,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun v _ => by nlinarith [sq_nonneg (3*(p v-mean p)-(q v-mean q))]

theorem spread (mix : G.Mixing) (n : ℕ) :
    energy (center (G.first m n)) ≤ 16 * energy (center (density m)) := by
  induction n with
  | zero =>
    have h : center (0 : V → ℚ) = 0 := by funext x; simp [center,mean]
    rw [first_zero,h,energy_zero]
    linarith [nonneg (center (density m))]
  | succ n ih =>
    rw [first_step]
    refine (split_energy _ _).trans ?_
    rw [← step_center]
    linarith [mix _ (centered (G.first m n))]

theorem covariance (mix : G.Mixing) (bin : ∀ e, m e ^ 2 = m e) (n : ℕ) :
    (mean fun v => density m v * G.first m n v) ≤
      n * mean (density m)^2 + 4 * mean (density m) := by
  let p := density m
  let q := G.first m n
  have bound (v : V) : p v * q v ≤
      2*(p v-mean p)^2 + (1/8)*(q v-mean q)^2 + mean p*q v + mean q*p v - mean p*mean q := by
    nlinarith [sq_nonneg (4*(p v-mean p)-(q v-mean q))]
  have h := Finset.sum_le_sum (s := Finset.univ) fun v _ => bound v
  simp only [Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at h
  rw [← sum_mean p,← sum_mean q,← sum_mean (fun v => p v*q v)] at h
  have y : mean q = n * mean p := G.expected m n
  have a : energy (center q) ≤ 16 * energy (center p) := G.spread m mix n
  have b : energy (center p) ≤ (Fintype.card V:ℚ) * mean p := base_energy m bin
  unfold energy center at a b
  rw [y] at h a
  change (mean fun v => p v*q v) ≤ n * mean p^2 + 4 * mean p
  apply le_of_mul_le_mul_left _ (size_pos V)
  linarith

end Graph

end CubicHP.PortWalk
