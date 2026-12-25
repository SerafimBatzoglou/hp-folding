module

public import CubicHP.TrackNotchTags

/-! A single evaluator for both placements of the stretch. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c i : U → ℕ}

theorem Num.pocket (p : Num x a) (q : Num x b) (m : Num x c) (j : Num x i) :
    Location x (fun v => Board.pocket (a v) (b v) (c v) (i v)) := by
  simp only [Board.pocket,ite_apply]
  have y := p.add (Num.lit _ 3)
  apply (q.eq (p.add (Num.lit _ 4))).loc
  · exact (j.cmp y).loc (.const _ (0,2,-1)) (Num.arch q (m.sub (Num.lit _ 1)) j 1 2 1 1 (-1))
  exact (j.cmp q).loc (Num.arch y q j 0 2 1 2 (-1)) (.const _ (1,1,-1))

theorem Num.notch (p : Num x a) (q : Num x b) (m : Num x c) (j : Num x i) :
    Location x (fun v => Board.notch (a v) (b v) (c v) (i v)) := by
  apply (j.cmp (p.add (Num.lit _ 2))).loc
  · exact (j.cmp p).loc (p.ramp j) ((j.cmp p.succ).loc (.const _ (0,1,0)) (.const _ (0,2,0)))
  exact (j.cmp (m.sub (Num.lit _ 1))).loc (p.pocket q m j)
    ((j.cmp m).loc (.const _ (1,1,0)) ((j.cmp m.succ).loc (.const _ (1,2,0)) (.const _ (2,2,0))))

end Cost

namespace Frontier.Interval.Edit

theorem notch_routes : TileRoutes notches := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    Board.notch (d.elapsed 1) (d.elapsed 3) (d.elapsed 4),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    exact Num.notch (e 1) (e 3) (e 4) p
  intro w o b a z d h u
  exact u.1.notch_paid h u.2

def afterNotch := removeTags afterReturns notches

theorem notch_count : afterNotch.length = 33 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_notch_suffice (p : TileRoutes afterNotch) (q : TileRoutes triples) : Target :=
  after_returns_suffice (notch_routes.remove p) q

end
end CubicHP.Ratio
