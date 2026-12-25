module

public import CubicHP.TrackDirectPaid

/-! The four clocks can be evaluated with two marker queries, a
bounded probe and the duration of the board. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c d i : U → ℕ}

theorem Num.directExit (q : Num x b) (r : Num x c) (n : Num x d) (j : Num x i) :
    Location x (fun v => Board.directExit (b v) (c v) (d v) (i v)) := by
  simp only [Board.directExit,ite_apply]
  have m := n.sub (Num.lit _ 2)
  have f := (j.cmp (n.sub (Num.lit _ 1))).loc (.const _ (1,2,0)) (.const _ (2,2,0))
  apply (n.eq (q.add (Num.lit _ 4))).loc
  · exact (j.cmp m).loc (.const _ (0,2,0)) f
  exact (j.cmp r).loc (Num.zig (q.add (Num.lit _ 2)) r j 0 2 0 (-1))
    ((j.cmp (m.sub (Num.lit _ 1))).loc (Num.arch r.succ (m.sub (Num.lit _ 1)) j 0 2 1 2 (-2))
      ((j.cmp m).loc (.const _ (1,2,-1)) f))

theorem Num.directPath (p : Num x a) (q : Num x b) (r : Num x c) (n : Num x d) (j : Num x i) :
    Location x (fun v => Board.directPath (a v) (b v) (c v) (d v) (i v)) := by
  apply (j.cmp q.succ).loc _ (q.directExit r n j)
  exact (j.cmp p).loc (p.ramp j) ((j.cmp (q.sub (Num.lit _ 1))).loc (.const _ (1,1,-1))
    ((j.cmp q).loc (.const _ (1,1,0)) (.const _ (0,1,0))))

end Cost

namespace Frontier.Interval.Edit

theorem direct_routes : TileRoutes directs := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).directPlan,?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have f := letterAt_time (z := z) i t v o b m (Num.lit _ 2)
    have k (a : ℕ) := test_code a i t v o b m n
    have later := (f.eq (Num.lit _ 5)).or (f.eq (Num.lit _ 15))
    have l := (k 158).or (later.or ((f.eq (Num.lit _ 18)).and ((k 98).or (k 99))))
    have r := hitAt_time (z := z) i t v o b m (Num.lit _ 2) (Num.lit _ 2)
    exact Num.directPath (e 1) (e 2) (l.cond r ((e 2).add (Num.lit _ 3))) board.duration p
  intro w o b a z d h u
  exact u.1.direct_paid h u.2

def afterDirect := removeTags afterNotch directs

theorem direct_count : afterDirect.length = 25 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_direct_suffice (p : TileRoutes afterDirect) (q : TileRoutes triples) : Target :=
  after_notch_suffice (direct_routes.remove p) q

end
end CubicHP.Ratio
