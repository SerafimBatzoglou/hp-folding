module

public import CubicHP.Within
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! A zig-zag step consists of a label move, a permutation of the base
    vertex controlled by that label, and another label move. -/
@[expose] public section
namespace CubicHP.Mix

variable {V A B : Type} (G : Moves V B) (H : Moves B A)

def rotate : Equiv.Perm (V × B) := Equiv.prodCongrLeft G

def zigzag : Moves (V × B) (A × A) :=
  fun p => ((internal V H p.1).trans (rotate G)).trans (internal V H p.2)

variable [Fintype A]

def rotated (f : V × B → ℚ) := f ∘ rotate G

theorem zig_walk (f : V × B → ℚ) :
    walk (zigzag G H) f = walk (internal V H) (rotated G (walk (internal V H) f)) := by
  funext x
  exact mean_pair (fun i => f (zigzag G H i x))

variable [Fintype B]
theorem rotation_mean (f : V × B → ℚ) :
    project (rotated G (project f)) = lift (B := B) (walk G (blockMean f)) := rfl

variable [Fintype V]
theorem rotation_energy (f : V × B → ℚ) : energy (rotated G f) = energy f :=
  Equiv.sum_comp (rotate G) (fun x => f x ^ 2)

theorem rotate_proj (bound : Shrinks G (1/16)) (f : V × B → ℚ) (bal : balanced f) :
    energy (project (rotated G (project f))) ≤ (1/16)*energy (project f) := by
  rw [rotation_mean,lift_energy,project,lift_energy,mul_left_comm (1/16 : ℚ)]
  exact mul_le_mul_of_nonneg_left (bound _ (block_balanced bal)) (Nat.cast_nonneg _)

variable [Nonempty B] [Nonempty A]
theorem zig_bound (bound : Shrinks G (1/16)) (small : Shrinks H (1/32)) :
    Shrinks (zigzag G H) (7/32) := by
  intro f bal
  rw [zig_walk]
  let y := walk (internal V H) f
  refine (inside_energy H (rotated G y) small).trans ?_
  have a := two_parts (project (rotated G y)) (project (rotated G (project f)))
  rw [← project_sub,show rotated G y - rotated G (project f) =
    rotated G (y - project f) from rfl] at a
  have b := project_le (rotated G (y - project f))
  rw [rotation_energy] at b
  have c : energy (y - project f) ≤ (1/32)*energy f := fluctuations H f small
  have e : energy y ≤ energy f := contract (internal V H) f
  rw [rotation_energy]
  linarith [rotate_proj G bound f bal,project_le f]

theorem squared (bound : Shrinks G (1/16)) (small : Shrinks H (1/32)) :
    Shrinks (compose (zigzag G H) (zigzag G H)) (1/16) := by
  intro f bal
  rw [chain]
  have step := zig_bound G H bound small
  linarith [step f bal,step _ (remains (zigzag G H) bal),nonneg f]

end CubicHP.Mix
