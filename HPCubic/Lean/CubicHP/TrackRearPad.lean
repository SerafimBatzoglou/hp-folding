module

public import CubicHP.TrackBelowClock

/-! Pay tags 5, 6, 122 and 145 at once, with or without a dummy. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit

theorem Job.Core.rear_paid {d : Job} (h : d.Core) (c : d.RearPad) :
    d.localBoard.Draw d.free (d.localBoard.subway (d.cornerTime 1) false) := by
  have s : d.Compact := by
    apply h.compact <;> unfold RearPad at c
    · unfold Lead; omega
    unfold Long; omega
  obtain ⟨w,u,m,f,g,x,y,r⟩ := h.known.rear_facts c
  have b := s.retained u
  have k := s.reset_clock h u (by rw [w]; exact r)
  rw [w] at k
  have a := h.below (by omega) (by omega)
    (fun _ _ => s.real_time h u (by omega))
    (fun _ _ => (s.real h u (by omega)).2) x y g.le
  exact a.paid h.known.live.ok ⟨show 2 < d.width by omega,h.known.tail_zero (by omega) f m,k⟩

theorem test_rear : CanTest Job.RearPad := by
  intro V y g j k i t v o b l n
  exact (test_code 5 i t v o b l n).or ((test_code 6 i t v o b l n).or
    ((test_code 122 i t v o b l n).or (test_code 145 i t v o b l n)))

theorem rear_routes : CoreRoutes Job.RearPad := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.subway (d.cornerTime 1) false,?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have q := base_time (z := z) i t v o b m
    have d := delayAt_time i o (tableFor t v o).2.2 q.succ (Num.lit _ 1)
    exact board.subway false d p
  intro w o b a z j h c
  exact h.rear_paid c

def AfterPads := CoreRoutes fun d => (d.Compact ∧ ¬d.FrontPad) ∧ ¬d.RearPad

theorem AfterPads.all (a : AfterPads) : RemainingTiles :=
  CoreRoutes.partition (P := Job.RearPad) (A := fun d => d.Compact ∧ ¬d.FrontPad)
    test_rear rear_routes a

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_pads_suffice (a : LongRoutes) (b : AfterPads) : Target :=
  after_front_suffice a b.all

end
end CubicHP.Ratio
