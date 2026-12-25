module

public import CubicHP.TrackJoinClock

/-! The join is the last unbounded row pattern. The remaining
evaluators need at most four edited intervals per block. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {s : U → Board} {t d e i : U → ℕ}

theorem Num.crossing (u : Num x t) (m : Num x d) (r : Num x e) (j : Num x i) :
    Location x (fun v => Board.crossing (t v) (d v) (e v) (i v)) := by
  have a : Num x (fun v => t v+1+(d v-t v-5)/2) :=
    u.succ.add (Num.div ((m.sub u).sub (Num.lit _ 5)) (Num.lit _ 2))
  have b : Num x (fun v => d v+1+(e v-d v-2)/2) :=
    m.succ.add (Num.div ((r.sub m).sub (Num.lit _ 2)) (Num.lit _ 2))
  apply (j.lt (Num.div u.succ (Num.lit _ 2))).loc (.xyz (.const _ 0) (.const _ 0) j.signed.neg)
  apply (j.cmp u).loc (.xyz (.const _ 0) (.const _ 1) (j.signed.sub u.signed))
  apply (j.cmp a).loc (.xyz (.const _ 0) (.const _ 2) ((u.signed.add (.const _ 1)).sub j.signed))
  apply (j.cmp (m.sub (Num.lit _ 3))).loc (.xyz (.const _ 0) (.const _ 3)
    ((j.signed.add (.const _ 3)).sub m.signed))
  apply (j.eq (m.sub (Num.lit _ 2))).loc (.const _ (1,3,0))
  apply (j.eq (m.sub (Num.lit _ 1))).loc (.const _ (1,2,0))
  apply (j.cmp m.succ).loc (.xyz (.const _ 1) (.const _ 1) (m.signed.sub j.signed))
  exact (j.cmp b).loc (.xyz (.const _ 1) (.const _ 2)
    ((m.signed.add (.const _ 1)).sub j.signed))
    (.xyz (.const _ 2) (.const _ 2) (j.signed.sub r.signed))

theorem BoardTime.joinWalk (p : BoardTime x s) (m : Num x t) (j : Num x i) :
    Location x (fun u => (s u).joinWalk (t u) (i u)) := by
  have y : Num x (fun u => (s u).time 1) := p.time id (Writes.input _) (Num.lit _ 1)
  have z : Num x (fun u => (s u).time 2) := p.time id (Writes.input _) (Num.lit _ 2)
  have a : Location x (fun u => (s u).joinHead (t u) (i u)) := by
    simp only [Board.joinHead,ite_apply]
    exact (z.eq (y.add (Num.lit _ 2))).loc (m.detour y j) (m.crossing y z j)
  simp only [Board.joinWalk,ite_apply]
  exact (p.width.eq (Num.lit _ 2)).loc a
    (p.finish (f := fun u => (s u).joinHead (t u)) true j a)

end Cost

namespace Frontier.Interval.Edit

theorem join_routes : JoinRoutes := by
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.joinWalk (d.cornerTime 0),?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have q := base_time (z := z) i t v o b m
    have k := delayAt_time i o (tableFor t v o).2.2 q (Num.lit _ 1)
    exact board.joinWalk k p
  intro w o b a z j h c
  exact h.join_paid c

theorem long_routes : LongRoutes := join_routes.all

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem fixed_tiles_suffice (b : AfterPads) : Target :=
  after_delay_suffice join_routes b

end
end CubicHP.Ratio
