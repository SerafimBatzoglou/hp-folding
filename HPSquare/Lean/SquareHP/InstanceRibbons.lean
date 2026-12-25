module

public import SquareHP.RigidIntervals
import Mathlib.Tactic.Linarith

/-! The literal word pays both radii at every mobile joint, including
    joints between successive frames. This permits any straight subrun
    to be selected without an extra numerical hypothesis. -/
@[expose] public section
namespace SquareHP.Rails

theorem Size.long_J (s : Size) : 1000000*s.unitZ < s.J := by
  have h : (1:ℤ) ≤ ((s.m:ℤ)+1)^2 := one_le_pow₀ (by omega)
  have p : 0 ≤ s.unitZ := by have := s.unit_lower; have := s.eta_pos; omega
  have a := le_mul_of_one_le_left p h
  have b := s.base_small
  unfold Size.baseLimit at b
  linarith only [a,b,p]

namespace Instance
variable (A : Instance)

theorem joint_margin {i : ℕ} (hi : i+1 < A.s.groups) :
    A.plan.z 10 i + A.plan.z 10 (i+1) + 2 ≤
      A.plan.movement 10 (i+1) false + A.plan.movement 10 (i+1) true := by
  have a := A.radius_eq (j := i) (by omega)
  have b := A.radius_eq hi
  have u := A.movement_eq (i+1) false
  have v := A.movement_eq (i+1) true
  have l := A.flat_bounds (j := i) (by omega)
  have r := A.flat_bounds hi
  have w := A.s.big
  have z := A.s.eta_pos
  have e := A.s.long_J
  have y := A.s.unit_lower
  have d := (A.internal_data (by omega) hi).2
  rw [Nat.add_sub_cancel] at d
  have g : A.desired (i+1) = A.s.J ∨ A.desired (i+1) = A.bridge ∨
      A.desired (i+1) = A.internalLength (i+1) := by
    unfold desired
    split_ifs <;> simp
  rcases g with g|g|g
  · omega
  · unfold bridge Size.lambdaZ at g
    omega
  omega

theorem straight {l : ℕ} (h : Size.Program.Block l) {a b : ℕ} (lt : a < b) :
    A.plan.Draws l a b := by
  apply A.plan.straight_ribbon A.scaled h lt
  by_cases rail : l = 10
  · subst l
    exact fun _ g _ _ => A.joint_margin g
  exact A.plan.rail_clear h rail _ _

theorem frame_train :
    A.plan.Draws 10 (A.plan.startRank 10 0) (A.plan.endRank 10 (10*A.s.m-1)) := by
  apply A.straight Size.Plan.mobileBlock
  have t := A.plan.place_lt 10 (show 29+33*0 < 43+33*(10*A.s.m-1) by omega)
  exact A.plan.spaced_slots 10 _ _ t

end Instance
end SquareHP.Rails
