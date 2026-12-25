module

public import CubicHP.TrackDoubleBendTags

/-! Compute the bend using constant-size arm clocks and the same
unbounded-height evaluators used by the mixed construction. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b c w d j : U → ℕ}

theorem Num.duoTimes (p : Num x a) (q : Num x b) :
    Times x (fun u => Single.duo (a u) (b u)) :=
  ⟨fun {_} g {_ _} s i => (i.eq (Num.lit _ 0)).cond (p.via g s) (q.via g s)⟩

theorem Num.doubleBend (p : Num x a) (q : Num x b) (r : Num x c) (s : Num x w)
    (m : Num x d) (i : Num x j) :
    Location x (fun u => Single.doubleBend (a u) (b u) (c u) (w u) (d u) (j u)) := by
  apply s.finish (f := fun u => Single.doubleArm (a u) (b u) (c u) (w u)) m i
  simp only [Single.doubleArm,ite_apply]
  exact (q.eq (Num.lit _ 2)).loc (q.repeatTime.bonus s.repeatTime (Num.lit _ 0) r i)
    ((p.duoTimes q).pair (s.duoTimes r) (Num.lit _ 1) i)

end Cost

namespace Frontier.Interval.Edit

theorem double_routes : TileRoutes doubleBends := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).doublePlan,?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ 1) (Num.lit _ k)
    have l := letterAt_time (z := z) i t v o b m (Num.lit _ 0)
    have h := selected_time (z := z) i t v o b m (Num.lit _ 0)
    have r := (list_test l elbowLabels).cond (h.sub (Num.lit _ 1)) (Num.lit _ 2)
    exact Num.withLadder (f := fun u =>
      let d := Job.mk (g u) t v o b (a u) (z u)
      Single.doubleBend d.elbowTime (d.elapsed 1) (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2))
      1 (e 2) (e 3) p (Num.doubleBend r (e 1) (q 1) (q 2) (e 2) p)
  intro w o b a z d h u
  exact u.1.double_paid h u.2

def afterBends := removeTags (removeTags afterRibbon singleBends) doubleBends

theorem bend_count : afterBends.length = 4 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_bends_suffice (p : TileRoutes afterBends) (q : TileRoutes afterRibbonTriples) :
    Target := after_ribbon_suffice (bend_routes.remove (double_routes.remove p)) q

end
end CubicHP.Ratio
