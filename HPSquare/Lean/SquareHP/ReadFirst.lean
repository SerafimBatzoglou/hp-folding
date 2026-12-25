module

public import SquareHP.RoadClear

/-! The first mark follows the last train rank by one flexible
    movement. Its run uses the actual ascent and the paid descent. -/
@[expose] public section
namespace SquareHP.Rails.Instance
open Draw
variable (A : Instance)

theorem first_mark : A.markIn A.s.m = A.trainEnd+1 := by
  have k : A.start A.s.m = 10*A.s.m := by
    unfold start
    split_ifs <;> omega
  have := A.s.pos
  have := A.s.enough
  rw [markIn,Size.Plan.marksStart,k,trainEnd,Size.Plan.endRank]
  rw [show 10+33*(10*A.s.m) = 43+33*(10*A.s.m-1) by omega]

theorem first_movement (r : ℕ) :
    A.plan.timer 10 r (A.trainEnd+1) = A.plan.timer 10 r A.trainEnd + A.s.J.toNat := by
  have e : A.plan.place 10 (10+33*A.start A.s.m) = A.trainEnd := Nat.succ.inj A.first_mark
  have h : A.plan.listStep 10 r (A.plan.place 10 (10+33*A.start A.s.m)) =
      A.plan.movement 10 (A.start A.s.m) false :=
    (A.plan.list_move 10 r (A.object_count_bound A.first_object)).1
  rw [e] at h
  rw [A.plan.timer_next,h,A.object_move A.first_object]

namespace Assignment
variable {A} (P : A.Assignment) {U L R : Regions} {n : Costs}

theorem FirstRoute.read (f : P.FirstRoute U) (g : P.TopRow P.firstCost n L R) :
    Spelled (A.plan.timer 10) P.sacrificed A.trainEnd (A.markIn A.s.m)
      (eastPort A.trainE A.s.frameY) (P.startPort A.s.m) (mergeSites U L) := by
  have b := f.trace.join g.enter (FirstRoute.touch_descent P f g)
  have d := b.recost (m := fun _ => A.s.J.toNat) g.paid
  rw [A.first_mark]
  exact d.spell _ (fun r _ => A.first_movement r) (east_rack _ _) (south_rack _ _)

theorem FirstRoute.before (f : P.FirstRoute U) (g : P.TopRow P.firstCost n L R) :
    Touch A.trainSites (mergeSites (mergeSites U L) R) (eastPort A.trainE A.s.frameY) := by
  apply Touch.append
  · apply (FirstRoute.touch_train P f).append
    intro r h s j p a b
    exact P.pass_train (A.visit_bound A.first_object) (g.room s j p b).1.1 h a
  exact fun _ h _ j p a b => P.area_train (g.inside _ j p b) h a

theorem FirstRoute.after (f : P.FirstRoute U) (g : P.TopRow P.firstCost n L R) :
    Touch (mergeSites A.trainSites (mergeSites (mergeSites U L) R))
      (P.exitSites A.lastObj) (P.endPort A.lastObj) := by
  apply Touch.prepend
  · apply g.last.prepend
    intro r h s j p a b
    rcases a with u|l
    · exact FirstRoute.apart_exit P f A.last_object r h s j p u b
    exact g.apart r h s j p l b
  intro r h s j p a b
  exact P.pass_train (A.visit_bound A.last_object) (P.exit_visit A.last_object s j p b).1 h a

end Assignment
end SquareHP.Rails.Instance
