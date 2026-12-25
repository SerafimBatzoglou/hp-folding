module

public import CubicHP.SmallGraph
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Separate the block averages from the centered fluctuations.
    The mean projection is a contraction even on unbalanced inputs. -/
@[expose] public section
namespace CubicHP.Mix

variable {V B : Type} [Fintype V] [Fintype B]

def blockMean (f : V × B → ℚ) (x : V) := mean fun b => f (x,b)
def lift (g : V → ℚ) (p : V × B) := g p.1
def project (f : V × B → ℚ) := lift (B := B) (blockMean f)

theorem lift_energy (g : V → ℚ) : energy (lift (B := B) g) = Fintype.card B * energy g := by
  simp [energy,lift,Fintype.sum_prod_type,nsmul_eq_mul,Finset.mul_sum]

theorem split_blocks (f : V × B → ℚ) : energy f = ∑ x, energy (fun i => f (x,i)) :=
  Fintype.sum_prod_type _

theorem block_balanced {f : V × B → ℚ} (h : balanced f) : balanced (blockMean f) := by
  rw [balanced,Fintype.sum_prod_type] at h
  simp only [balanced,blockMean,mean,div_eq_mul_inv,← Finset.sum_mul,h,zero_mul]

omit [Fintype V] in
theorem project_sub (f g : V × B → ℚ) : project (f-g) = project f - project g := by
  funext p
  exact mean_sub (fun i => f (p.1,i)) (fun i => g (p.1,i))

variable [Nonempty B]
theorem orthogonal (f : V × B → ℚ) :
    energy (f-project f) = energy f - energy (project f) := by
  rw [split_blocks,split_blocks f,split_blocks (project f),← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  have e := variance (fun i => f (x,i))
  simpa only [energy,project,Pi.sub_apply,lift,blockMean,center,Finset.sum_const,
    Finset.card_univ,nsmul_eq_mul] using e

theorem project_le (f : V × B → ℚ) : energy (project f) ≤ energy f :=
  sub_nonneg.mp ((orthogonal f) ▸ nonneg (f-project f) : 0 ≤ energy f - energy (project f))

theorem residual_le (f : V × B → ℚ) : energy (f-project f) ≤ energy f := by
  rw [orthogonal]
  exact sub_le_self _ (nonneg _)

end CubicHP.Mix
