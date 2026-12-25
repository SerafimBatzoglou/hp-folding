module

public import CubicHP.Projectors
import Mathlib.Tactic.Ring.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Translation along a moment-curve direction. Averaging along each
    such line gives a commuting family of orthogonal projections. -/
@[expose] public section
namespace CubicHP.Mix
abbrev Space (F : Type) (m : ℕ) := Fin m → F

variable {F : Type} [Field F] {m : ℕ}

def shift (a b : F) : Space F m := fun j => b * a ^ j.val
def line (a : F) : Moves (Space F m) F := fun b => Equiv.addRight (shift a b)

theorem line_add (a b c : F) (x : Space F m) :
    line a c (line a b x) = line a (c+b) x := by
  funext j
  change x j + b * a ^ j.val + c * a ^ j.val = x j + (c+b) * a ^ j.val
  ring

variable [Fintype F]

theorem invariant (a b : F) (f : Space F m → ℚ) (x : Space F m) :
    walk (line a) f (line a b x) = walk (line a) f x := by
  unfold walk
  simp only [line_add]
  exact mean_perm (Equiv.addRight b) (fun c => f (line a c x))

theorem average_twice (a : F) (f : Space F m → ℚ) :
    walk (line a) (walk (line a) f) = walk (line a) f := by
  funext x
  rw [walk]
  simp only [invariant,mean_const]

theorem swap (a b : F) (f : Space F m → ℚ) :
    walk (line a) (walk (line b) f) = walk (line b) (walk (line a) f) := by
  funext x
  have e (u v : F) : line b v (line a u x) = line a u (line b v x) := add_right_comm _ _ _
  simp only [walk,mean,e,div_eq_mul_inv,← Finset.sum_mul]
  rw [Finset.sum_comm]

theorem invariant_inner (a : F) (f : Space F m → ℚ) :
    (∑ x, f x * walk (line a) f x) = energy (walk (line a) f) := by
  rw [← mass (line a) (fun x => f x * walk (line a) f x)]
  apply Finset.sum_congr rfl
  intro x _
  rw [walk]
  simp only [invariant,mean,← Finset.sum_mul]
  unfold walk mean
  ring

theorem line_energy (a : F) (f : Space F m → ℚ) :
    energy (walk (line a) f) + energy (f - walk (line a) f) = energy f := by
  have eq (x) : (f - walk (line a) f) x ^ 2 =
      f x ^ 2 + walk (line a) f x ^ 2 - 2 * (f x * walk (line a) f x) := by
    simp only [Pi.sub_apply]
    ring
  unfold energy
  simp only [eq,Finset.sum_sub_distrib,Finset.sum_add_distrib,← Finset.mul_sum,invariant_inner]
  unfold energy
  ring

theorem lines (m : ℕ) : Projections (fun a : F => walk (line (m := m) a)) :=
  ⟨fun _ _ h => remains _ h,fun _ => walk_zero _,fun _ => walk_sub _,
    average_twice,swap,line_energy⟩

end CubicHP.Mix
