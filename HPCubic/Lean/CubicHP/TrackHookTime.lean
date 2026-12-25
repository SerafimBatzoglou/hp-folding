module

public import CubicHP.TrackHookTags

/-! Cost of reaching the marked interior H and traversing the
ground hook backwards. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c d i : U → ℕ}

theorem Num.hookPath (u : Num x a) (t : Num x b) (p : Num x c) (n : Num x d) (j : Num x i) :
    Location x (fun w => Board.hookPath (a w) (b w) (c w) (d w) (i w)) := by
  have v := p.sub (Num.lit _ 1)
  have m := t.sub (Num.lit _ 1)
  have s := n.sub (Num.lit _ 2)
  have h := Num.div ((n.sub p).sub (Num.lit _ 4)) (Num.lit _ 2)
  apply (j.cmp v).loc
  · exact (j.cmp u).loc (u.ramp j)
      ((j.cmp m).loc (Num.arch u.succ m j (-1) 1 (-1) 2 (-1))
        ((j.cmp t).loc (.const _ (0,2,-1)) (Num.arch t.succ v j 1 2 1 1 (-1))))
  exact (j.cmp s).loc (h.hook (s.sub j))
    ((j.cmp (n.sub (Num.lit _ 1))).loc (.const _ (1,2,0)) (.const _ (2,2,0)))

end Cost

namespace Frontier.Interval.Edit

theorem hook_routes : TileRoutes hooks := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    Board.hookPath (d.elapsed 1) (d.selected 1) (d.elapsed 2) (d.elapsed 3),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have r := selected_time (z := z) i t v o b m (Num.lit _ 1)
    exact Num.hookPath (e 1) r (e 2) (e 3) p
  intro w o b a z d h u
  exact u.1.hook_paid h u.2

end Frontier.Interval.Edit
end
end CubicHP.Ratio
