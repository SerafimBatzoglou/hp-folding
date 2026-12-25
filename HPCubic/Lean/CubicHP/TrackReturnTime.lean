module

public import CubicHP.TrackReturnTags

/-! Compute the return to the corner in polynomial time. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c i : U → ℕ}

theorem Num.returnFront (p : Num x a) (q : Num x b) (j : Num x i) :
    Location x (fun v => Board.returnFront (a v) (b v) (i v)) := by
  have m := q.sub (Num.lit _ 1)
  exact (j.cmp p).loc (p.ramp j) ((j.cmp (m.sub (Num.lit _ 1))).loc
    (Num.arch p.succ (m.sub (Num.lit _ 1)) j 0 2 1 2 (-1))
    ((j.cmp m).loc (.const _ (1,1,-1)) (.const _ (1,1,0))))

theorem Num.returnRear (q : Num x b) (n : Num x c) (j : Num x i) :
    Location x (fun v => Board.returnRear (b v) (c v) (i v)) := by
  have m := n.sub (Num.lit _ 2)
  exact (j.cmp q.succ).loc (.const _ (0,1,0)) ((j.cmp (m.sub (Num.lit _ 1))).loc
    (Num.arch (Count.succ q.succ) (m.sub (Num.lit _ 1)) j (-1) 1 (-1) 2 0)
    ((j.cmp m).loc (.const _ (0,2,0)) ((j.cmp (n.sub (Num.lit _ 1))).loc
      (.const _ (1,2,0)) (.const _ (2,2,0)))))

theorem Num.returning (p : Num x a) (q : Num x b) (n : Num x c) (j : Num x i) :
    Location x (fun v => Board.returning (a v) (b v) (c v) (i v)) :=
  (j.cmp q).loc (p.returnFront q j) (q.returnRear n j)

end Cost

namespace Frontier.Interval.Edit

theorem return_routes : TileRoutes returns := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    Board.returning (d.elapsed 1) (d.elapsed 2) (d.elapsed 3),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    exact Num.returning (e 1) (e 2) (e 3) p
  intro w o b a z d h u
  exact u.1.return_paid h u.2

def afterReturns := removeTags afterPairs returns

theorem return_count : afterReturns.length = 37 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_returns_suffice (p : TileRoutes afterReturns) (q : TileRoutes triples) : Target :=
  after_pairs_suffice (return_routes.remove p) q

end
end CubicHP.Ratio
