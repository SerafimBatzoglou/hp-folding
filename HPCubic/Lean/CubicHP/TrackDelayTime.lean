module

public import CubicHP.TrackDelay

/-! Compute the delay by timestamp probes and the two possible entrances. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

theorem Cost.BoardTime.delay {U : Type} {x : U → Bits} {s : U → Board}
    {a b i : U → ℕ} (p : BoardTime x s) (m : Num x a) (n : Num x b) (j : Num x i) :
    Location x (fun u => (s u).delay (a u) (b u) (i u)) := by
  have y : Num x (fun u => (s u).time 1) := p.time id (Writes.input _) (Num.lit _ 1)
  have z : Num x (fun u => (s u).time 2) := p.time id (Writes.input _) (Num.lit _ 2)
  simp only [Board.delay,ite_apply]
  apply (y.eq (Num.lit _ 2)).loc _ (p.subway true m j)
  apply p.finish (f := fun u => Board.leftTurn
    ((s u).time 2-(s u).time 1-b u) ((s u).time 2)) true j
  exact Location.trackMirror (Num.lit _ 3)
    (Num.detour ((z.sub y).sub n) (z.sub (Num.lit _ 2)) (z.sub j))

namespace Frontier.Interval.Edit

theorem delay_routes : CoreRoutes fun d => d.op.code = 3 := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.delay (d.cornerTime 1) d.later,?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have q := base_time (z := z) i t v o b m
    have k (r : ℕ) := delayAt_time i o (tableFor t v o).2.2 q.succ (Num.lit _ r)
    exact board.delay (k 1) (k 2) p
  intro w o b a z j h c
  exact h.delay_paid c

def JoinRoutes := CoreRoutes fun d => d.op.code = 2

theorem JoinRoutes.all (a : JoinRoutes) : LongRoutes := by
  apply CoreRoutes.partition (P := fun d => d.op.code = 3) (A := Job.Long)
    (test_code 3) delay_routes
  intro t v
  obtain ⟨f,p,c⟩ := a t v
  refine ⟨f,p,?_⟩
  intro w o u i j d h e
  exact c w o u i j h (e.1.resolve_right e.2)

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_delay_suffice (a : JoinRoutes) (b : AfterPads) : Target :=
  after_pads_suffice a.all b

end
end CubicHP.Ratio
