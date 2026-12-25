module

public import CubicHP.FiberMean
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Apply the smaller graph separately inside every label block.
    Its spectral bound controls the residual from the block mean. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A B : Type} [Fintype A]
def internal (V : Type) (H : Moves B A) : Moves (V × B) A :=
  fun i => Equiv.prodCongr (Equiv.refl _) (H i)

variable (H : Moves B A) (f : V × B → ℚ)
theorem block_walk (x : V) :
    (fun i => walk (internal V H) f (x,i)) = walk H (fun i => f (x,i)) := rfl

variable [Fintype B] [Nonempty A]
theorem same_mean : project (walk (internal V H) f) = project f := by
  funext p
  simp only [project,lift,blockMean,block_walk,mean,mass]

variable [Fintype V] [Nonempty B]

theorem fluctuations (small : Shrinks H (1/32)) :
    energy (walk (internal V H) f - project f) ≤ (1/32)*energy f := by
  rw [← same_mean H f,split_blocks,split_blocks f,Finset.mul_sum]
  refine Finset.sum_le_sum fun x _ => ?_
  let u := fun i => f (x,i)
  change energy (center (walk H u)) ≤ (1/32)*energy u
  rw [← walk_center]
  refine (small _ (centered u)).trans (mul_le_mul_of_nonneg_left ?_ (by decide +kernel))
  rw [variance]
  exact sub_le_self _ (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

theorem inside_energy (small : Shrinks H (1/32)) :
    energy (walk (internal V H) f) ≤ energy (project f) + (1/32)*energy f := by
  have t := fluctuations H f small
  rw [← same_mean H f,orthogonal,same_mean] at t
  linarith

end CubicHP.Mix
