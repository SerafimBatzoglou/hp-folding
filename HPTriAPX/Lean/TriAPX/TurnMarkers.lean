module
public import TriAPX.MarkerSizes

/-! Install one marker group at every turn and identify each marker's
absolute time in the near-to-far reading. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions
variable (P : Dimensions) {t i : ℕ} {f : Bool}

theorem oneIndex (h : t < P.q) : P.atTurn t < P.count (side t) := by
  have e := P.index (t := t) (j := 0) (by omega) (by simp [copies,h])
  exact e.2.1

def turnGroup (t : ℕ) : P.Group :=
  if h : t < P.q then P.oneMark (side t) (P.oneIndex h) else P.repeated (side t)

theorem groupSide (t : ℕ) : (P.turnGroup t).f = side t := by
  unfold turnGroup; split <;> rfl

theorem groupSpan (t : ℕ) : (P.turnGroup t).span = P.bandWidth t ∧
    (P.turnGroup t).duration = P.bandTime t := by
  unfold turnGroup bandWidth bandTime
  split
  · rename_i h
    have e := P.oneSize _ (P.oneIndex h)
    exact ⟨e.1,e.2.1⟩
  exact P.repeatedSize _

theorem groupFirst (h : t ≤ P.q+1) : (P.turnGroup t).first = P.atTurn t := by
  unfold turnGroup
  split
  · rfl
  change P.stem (side t) = P.atTurn t
  have := P.counts
  unfold stem singles atTurn side
  split <;> simp only [decide_eq_true_eq] at * <;> omega

theorem groupX (h : t ≤ P.q+1) : (P.turnGroup t).loc 0 = orderX (side t) (P.turnX t) := by
  rw [Group.loc,Group.x,P.groupSide,P.groupFirst h,Nat.add_zero]
  rfl

theorem groupCount (t : ℕ) : (P.turnGroup t).n = P.copies t := by
  unfold turnGroup copies; split <;> rfl

namespace Rail
variable {P} (R : Rail P)

theorem markerTime (a : P.initial f ≤ i) :
    R.tick f i = R.turnTime (P.turn f i) +
      (P.turnGroup (P.turn f i)).arrival (i-P.stem f) := by
  rcases lt_or_ge i (P.stem f) with h|h
  · have m := R.midEq a h
    rw [m.1,turnTime,ite_eq_left m.2.1,turnGroup,dite_eq_left m.2.1,
      Nat.sub_eq_zero_of_le h.le,(P.oneSize _ _).2.2,add_zero]
  have e : ¬ P.turn f i < P.q := by
    rw [P.final f h]
    split <;> omega
  rw [R.endEq h,turnTime,ite_eq_right e,turnGroup,dite_eq_right e,P.turnSide,
    P.repeatedArrival,Nat.add_sub_of_le h]

end Rail
end TriAPX.Patch.Dimensions
