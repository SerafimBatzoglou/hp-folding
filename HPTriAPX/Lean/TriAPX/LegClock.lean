module
public import TriAPX.FloorClear

/-! One recurrence for the q ordinary rows and the unmodified floor.
Each turn includes ten horizontal steps before and after its markers. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {t : ℕ}

def bandWidth (t : ℕ) := if t < P.q then P.tw t else P.turns.span (side t)
def bandTime (t : ℕ) := if t < P.q then 2*P.tw t else P.turns.duration (side t)
def outerFoot (t : ℕ) := if side t then P.turnX t + P.bandWidth t+10
  else P.turnX t - P.bandWidth t-10

theorem lastLeft : side P.q = false := by
  simp only [side,decide_eq_false_iff_not]
  have := P.counts
  omega

theorem lastRight : side (P.q+1) = true := by
  simp only [side,decide_eq_true_eq]
  have := P.counts
  omega

theorem singleOuter (h : t < P.q) : P.outerFoot t = P.singleFoot t := by
  simp only [outerFoot,bandWidth,ite_eq_left h,singleFoot]

theorem floorFeet : P.outerFoot P.q = P.floorL ∧ P.innerFoot (P.q+1) = P.floorR := by
  simp only [outerFoot,bandWidth,innerFoot,P.turnX_eq (Nat.le_succ P.q),P.turnX_eq le_rfl,
    lt_self_iff_false,P.lastLeft,P.lastRight,Bool.false_eq_true,ite_false,ite_true,floorL,floorR]
  trivial

namespace Rail
variable {P} (R : Rail P)

def turnTime (t : ℕ) := if t < P.q then R.u t else R.group (side t)
def legTime (t : ℕ) := R.turnTime t + P.bandTime t + 10
def legLen (t : ℕ) := if t < P.q then R.rowLen t else P.turns.floorSteps P.M P.T P.q

theorem oldTime (h : t < P.q) : R.legTime t = R.rowBase t := by
  simp only [legTime,turnTime,bandTime,ite_eq_left h,rowBase]

theorem untilFloor (h : t ≤ P.q) : R.turnTime t = R.u t := by
  rcases lt_or_eq_of_le h with l|rfl
  · exact ite_eq_left l
  simp only [turnTime,lt_self_iff_false,ite_false,P.lastLeft,R.left,cut]

theorem lastTime : R.turnTime (P.q+1) = R.group true := by
  rw [turnTime,ite_eq_right (by omega),P.lastRight]

theorem legStep (h : t ≤ P.q) :
    R.turnTime (t+1) = R.legTime t+R.legLen t+10 := by
  rcases lt_or_eq_of_le h with l|rfl
  · rw [R.untilFloor l,R.oldTime l,legLen,ite_eq_left l,R.rise]
  rw [R.lastTime]
  simp only [legTime,turnTime,bandTime,legLen,lt_self_iff_false,ite_false,P.lastLeft,
    group,Bool.false_eq_true,ite_true,Anchors.Turns.cross]
  ring

theorem firstTime : R.turnTime 0 = R.base := by
  rw [R.untilFloor (Nat.zero_le _)]
  simp [u]

theorem exitTime :
    R.finish = R.legTime (P.q+1) + (P.east-P.outerFoot (P.q+1)) := by
  rw [legTime,R.lastTime,outerFoot,P.turnX_eq le_rfl]
  simp only [bandWidth,bandTime,ite_eq_right (show ¬P.q+1 < P.q by omega),
    P.lastRight,ite_true,finish,east]
  ring

end Rail
end TriAPX.Patch.Dimensions
