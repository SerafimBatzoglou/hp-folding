module

public import CubicHP.CutEnergy
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Count outgoing ports directly. Each port has its own index,
    so parallel edges and stationary steps need no special cases. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A : Type} [Fintype V] [Fintype A] [DecidableEq V]
  (G : Moves V A) (S : Finset V)

def exits := Finset.univ.filter (fun p : V × A => p.1 ∈ S ∧ G p.2 p.1 ∉ S)

theorem exit_sum :
    ((exits G S).card : ℚ) = ∑ x, ∑ i, mark S x * (mark S x - mark S (G i x)) := by
  rw [exits,Finset.card_filter,Fintype.sum_prod_type]
  push_cast
  refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun i _ => ?_
  by_cases h : x ∈ S <;> by_cases j : G i x ∈ S <;> simp [mark,h,j]

theorem exit_energy :
    Fintype.card A * (energy (mark S) - energy (walk G (mark S))) ≤
      2 * ((exits G S).card : ℚ) := by
  rw [exit_sum,energy,energy,← Finset.sum_sub_distrib,Finset.mul_sum,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro x _
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul]
  by_cases e : Nonempty A
  · have eq := sum_mean (fun i => mark S (G i x))
    rw [← eq]
    change _ ≤ 2 * (mark S x * (_ - (Fintype.card A : ℚ) * walk G (mark S) x))
    nlinarith only [mul_nonneg (Nat.cast_nonneg (Fintype.card A) : (0:ℚ) ≤ _)
      (sq_nonneg (mark S x - walk G (mark S) x))]
  · have := not_nonempty_iff.mp e
    simp

variable [Nonempty V] [Nonempty A]
theorem expansion (mixes : Shrinks G (1/16)) (big : 5 ≤ Fintype.card A) {k : ℕ}
    (a : k ≤ S.card) (b : k+S.card ≤ Fintype.card V) : k ≤ (exits G S).card := by
  have low := centered_lower S a b
  have h := loss G mixes (mark S)
  have p : (5:ℚ) ≤ Fintype.card A := by exact_mod_cast big
  have k0 : (0:ℚ) ≤ k := Nat.cast_nonneg k
  have cmp := mul_le_mul_of_nonneg_right p (show
    0 ≤ energy (mark S) - energy (walk G (mark S)) by linarith)
  have : (k:ℚ) ≤ (exits G S).card := by linarith [exit_energy G S]
  exact_mod_cast this

end CubicHP.Mix
