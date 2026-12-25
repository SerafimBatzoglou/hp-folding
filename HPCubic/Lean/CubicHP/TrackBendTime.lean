module

public import CubicHP.TrackBendTags

/-! The one-pair branch uses two constant clocks and level zero. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b d j : U → ℕ}

theorem Num.repeatTime (h : Num x a) : Times x (fun u _ => a u) :=
  ⟨fun {_} g {_ _} s _ => h.via g s⟩

theorem Num.singleBend (p : Num x a) (q : Num x b) (m : Num x d) (i : Num x j) :
    Location x (fun u => Single.singleBend (a u) (b u) (d u) (j u)) :=
  q.finish (f := fun u => Single.pair 0 (fun _ => a u) (fun _ => b u)) m i
    (p.repeatTime.pair q.repeatTime (Num.lit _ 0) i)

end Cost

namespace Frontier.Interval.Edit

theorem bend_routes : TileRoutes singleBends := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).singlePlan,?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q := hitAt_time (z := z) i t v o b m (Num.lit _ 1) (Num.lit _ 1)
    exact Num.withLadder (f := fun u =>
      let d := Job.mk (g u) t v o b (a u) (z u)
      Single.singleBend (d.elapsed 1) (d.hitAt 1 1) (d.elapsed 2))
      1 (e 2) (e 3) p (Num.singleBend (e 1) q (e 2) p)
  intro w o b a z d h u
  exact u.1.bend_paid h u.2

end Frontier.Interval.Edit
end
end CubicHP.Ratio
