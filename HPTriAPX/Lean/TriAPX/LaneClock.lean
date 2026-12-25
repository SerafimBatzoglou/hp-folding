module
public import TriAPX.InstallDisks

/-! Translate the two foot times on every row to signed time.
The far foot on row q uses the first copy of the left floor group. -/
@[expose] public section
namespace TriAPX.Patch.Dimensions.Rail
open RowClock
variable {P : Dimensions} (S : Rail P) (r : Lane P)

theorem timeAt (f : Bool) : r.time S.J f = S.u (r.turnAt f)+1 := by
  have a := S.atSocket (r.sides f).2
  rw [(r.sides f).1] at a
  rw [Lane.time,S.reading]
  exact congrArg (· + 1) a

theorem widthAt (f : Bool) : P.tw (r.turnAt f) = r.width f := by
  rw [tw,(r.sides f).1]
  rfl

theorem near : r.time S.J r.forward+2*r.width r.forward+9 = S.rowBase (r.i-1) := by
  rw [S.timeAt,←widthAt]
  simp only [Lane.turnAt,ite_true,rowBase]
  ring

theorem far : r.time S.J (!r.forward)-11 = S.rowBase (r.i-1)+S.rowLen (r.i-1) := by
  have y : r.turnAt (!r.forward) = r.i := by simp [Lane.turnAt]
  have t := S.rise (r.i-1)
  rw [Nat.sub_add_cancel r.valid.1] at t
  rw [S.timeAt,y,t]
  ring

theorem endpoints :
    r.L S.J = (if r.forward then -(S.rowBase (r.i-1)+S.rowLen (r.i-1))
      else S.rowBase (r.i-1)) ∧
    r.R S.J = (if r.forward then -S.rowBase (r.i-1)
      else S.rowBase (r.i-1)+S.rowLen (r.i-1)) := by
  have a := S.near r
  have b := S.far r
  cases h : r.forward <;>
    simp only [Lane.L,Lane.R,h,orient,Bool.not_true,Bool.not_false,ite_true,Bool.false_eq_true,
      ite_false] at a b ⊢ <;> omega

theorem elapsed : r.R S.J - r.L S.J = S.rowLen (r.i-1) := by
  rw [(S.endpoints r).1,(S.endpoints r).2]
  split <;> omega

end TriAPX.Patch.Dimensions.Rail
