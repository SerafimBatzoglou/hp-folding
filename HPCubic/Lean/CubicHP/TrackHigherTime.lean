module

public import CubicHP.TrackHigherTags

/-! Evaluating the higher entrance, with the same reversed hook. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c d i : U → ℕ}

theorem Num.higher (t : Num x a) (u : Num x b) (p : Num x c) (n : Num x d) (j : Num x i) :
    Location x (fun w => Board.higher (a w) (b w) (c w) (d w) (i w)) := by
  have v := p.sub (Num.lit _ 1)
  have m := u.sub (Num.lit _ 1)
  have s := n.sub (Num.lit _ 2)
  have h := Num.div ((n.sub p).sub (Num.lit _ 4)) (Num.lit _ 2)
  apply (j.cmp v).loc
  · apply (j.cmp u).loc
    · apply (j.cmp t).loc
      · exact (j.cmp (Num.lit _ 1)).loc (.xyz (.const _ 0) (.const _ 0) j.signed.neg)
          (Num.arch (Num.lit _ 2) t j 0 0 0 1 (-2))
      exact (j.cmp m).loc (Num.zig t.succ m j (-1) 1 (-2) (-1)) (.const _ (0,1,-1))
    have r := v.sub (Num.lit _ 1)
    exact (j.cmp r).loc (Num.arch u.succ r j 0 2 1 2 (-1)) (.const _ (1,1,-1))
  exact (j.cmp s).loc (h.hook (s.sub j))
    ((j.cmp (n.sub (Num.lit _ 1))).loc (.const _ (1,2,0)) (.const _ (2,2,0)))

end Cost

namespace Frontier.Interval.Edit

theorem higher_routes : TileRoutes highers := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    Board.higher (d.selected 0) (d.elapsed 1) (d.elapsed 2) (d.elapsed 3),?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have r := selected_time (z := z) i t v o b m (Num.lit _ 0)
    exact Num.higher r (e 1) (e 2) (e 3) p
  intro w o b a z d h u
  exact u.1.higher_paid h u.2

def afterHooks := removeTags (removeTags afterDirect hooks) highers

theorem hook_count : afterHooks.length = 19 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_hooks_suffice (p : TileRoutes afterHooks) (q : TileRoutes triples) : Target :=
  after_direct_suffice (hook_routes.remove (higher_routes.remove p)) q

end
end CubicHP.Ratio
