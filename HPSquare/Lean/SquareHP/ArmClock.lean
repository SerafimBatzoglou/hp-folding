module

public import SquareHP.MobileDrawing

/-! Read a literal H index on the whole tape as elapsed time along
    its physical row, going from the left end to the right end. -/
@[expose] public section
namespace SquareHP.Rails.Size
namespace Program
variable {s : Size} (B : s.Program)

noncomputable def armClock (x : HPos B.schedule.tape.word) :=
  let t := (B.arm x).val
  if t < 11 then x.val.val-B.schedule.firstTime t else B.schedule.lastTime t-x.val.val

theorem arm_clock (x : HPos B.schedule.tape.word) :
    B.armClock x = ∑ i ∈ Finset.range (B.loc x), B.intra (B.lineNo x) i := by
  have a := B.schedule.interval (B.arm x).isLt (j := 0) (n := B.loc x)
    (by rw [Nat.zero_add]; exact B.loc_bound x)
  simp only [Nat.zero_add] at a
  change (if (B.arm x).val < 11 then
    B.schedule.time (B.arm x).val (B.loc x) = B.schedule.time (B.arm x).val 0 +
      ∑ i ∈ Finset.range (B.loc x), B.intra (B.lineNo x) i
    else B.schedule.time (B.arm x).val 0 = B.schedule.time (B.arm x).val (B.loc x) +
      ∑ i ∈ Finset.range (B.loc x), B.intra (B.lineNo x) i) at a
  simp only [armClock,B.time_of x]
  split
  next h =>
    rw [ite_eq_left h] at a
    have e : B.schedule.time (B.arm x).val 0 = B.schedule.firstTime (B.arm x).val := by
      simp only [Schedule.time,ite_eq_left h,Nat.add_zero,Schedule.firstTime]
    rw [a,e,Nat.add_sub_cancel_left]
  next h =>
    rw [ite_eq_right h] at a
    have e : B.schedule.time (B.arm x).val 0 = B.schedule.lastTime (B.arm x).val := by
      simp only [Schedule.time,ite_eq_right h,Nat.zero_add,Schedule.lastTime]
    rw [← e,a,Nat.add_sub_cancel_left]

end Program

namespace Plan
variable (P : Plan) {l r : ℕ}

theorem printed_tick (m : Program.Block l) (i : r ≤ 4)
    (x : HPos P.program.schedule.tape.word) (h : P.program.lineNo x = l+r) :
    P.program.armClock x = P.timer l r (P.program.loc x) := by
  rw [P.program.arm_clock,h,P.read m i]
  rfl

theorem in_body_iff (m : Program.Block l) (j : ℕ) :
    P.size.InBody l j ↔ P.size.guards/2 ≤ j ∧ j ≤ P.finish l := by
  have u := P.size.bounds l
  have v := P.size.lower
  rw [P.finish_eq m]
  unfold InBody
  have t : 0 < P.size.guards := by unfold guards anchor; omega
  omega

end Plan
end SquareHP.Rails.Size
