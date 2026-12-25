module

public import CubicHP.TrackRibbonClock

/-! All three height formulas are polynomial-time queries. -/
@[expose] public section
namespace CubicHP.Ratio.Frontier.Interval.Edit
open Bands Cost CubicHP.Machine.Stack
noncomputable section
variable {U : Type} {x : U → Bits} {w : U → Word} {a z : U → ℕ}
    (i : Input x w) (t v : Index) (o b : Bool) (m : Num x a)

include i m

theorem extra_time (j n : ℕ) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).extraPairs j n) := by
  have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
  exact Cost.Num.div (((e (j+1)).sub (e j)).sub (Num.lit _ n)) (Num.lit _ 2)

theorem left_time (j : ℕ) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).leftPairs j) := by
  have e := elapsed_time (z := z) i t v o b m (Num.lit _ j)
  have f := hitAt_time (z := z) i t v o b m (Num.lit _ j) (Num.lit _ 2)
  exact Cost.Num.div ((f.sub e).sub (Num.lit _ 3)) (Num.lit _ 2)

theorem right_time (j : ℕ) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).rightPairs j) := by
  have e := elapsed_time (z := z) i t v o b m (Num.lit _ (j+1))
  have f := hitAt_time (z := z) i t v o b m (Num.lit _ j) (Num.lit _ 2)
  exact Cost.Num.div ((e.sub f).sub (Num.lit _ 3)) (Num.lit _ 2)

end
end CubicHP.Ratio.Frontier.Interval.Edit
