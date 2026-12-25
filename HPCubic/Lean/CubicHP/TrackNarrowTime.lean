module

public import CubicHP.TrackNarrowTags

/-! A fixed number of tests selects the path. The ordinary elastic
evaluator then computes its requested position. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Weave Cost Elastic CubicHP.Machine.Stack
noncomputable section

namespace Cost
variable {U : Type} {x : U → Bits} {a b u c w d j : U → ℕ}

theorem Num.six (p : Num x a) (q : Num x b) (r : Num x u) (s : Num x c)
    (y : Num x w) (m : Num x d) (k : ℕ) :
    Num x (fun v => Elastic.six (a v) (b v) (u v) (c v) (w v) (d v) k) := by
  match k with
  | 0 => exact Num.lit _ 0
  | 1 => exact p
  | 2 => exact q
  | 3 => exact r
  | 4 => exact s
  | 5 => exact y
  | _+6 => exact m

theorem Num.narrow (p : Num x a) (q : Num x b) (r : Num x u) (s : Num x c)
    (y : Num x w) (m : Num x d) (i : Num x j) :
    Location x (fun v => narrowPath (a v) (b v) (u v) (c v) (w v) (d v) (j v)) := by
  have f (z : Elastic.Route) := elastic z (p.six q r s y m) i
  have l := p.eq (Num.lit _ 3)
  simp only [narrowPath,ite_apply]
  apply (m.eq (y.add (Num.lit _ 3))).loc (f narrow0)
  apply (s.eq (r.add (Num.lit _ 3))).loc (f narrow1)
  apply (r.eq (q.add (Num.lit _ 3))).loc (f narrow2)
  apply (q.eq (p.add (Num.lit _ 2))).loc (f narrow3)
  apply (y.eq (s.add (Num.lit _ 2))).neg.loc (f narrow4)
  exact (m.eq (y.add (Num.lit _ 5))).loc (l.loc (f narrow5) (f narrow6))
    (l.loc (f narrow7) (f narrow8))

end Cost

namespace Frontier.Interval.Edit

theorem narrow_routes : TileRoutes narrowTags := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z => (Job.mk w t v o b a z).narrowPlan,?_,?_⟩
  · intro W y g i o b a z j m n p
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have q (k : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ 1) (Num.lit _ k)
    have l := letterAt_time (z := z) i t v o b m (Num.lit _ 0)
    have r := (l.eq (Num.lit _ 15)).cond (Num.lit _ 2) (Num.lit _ 1)
    have h := hitAt_time (z := z) i t v o b m (Num.lit _ 0) r
    have k := hitAt_time (z := z) i t v o b m (Num.lit _ 0) r.succ
    exact Num.withLadder (f := fun u =>
      let d := Job.mk (g u) t v o b (a u) (z u)
      narrowPath (d.hitAt 0 d.probeRank) (d.hitAt 0 (d.probeRank+1)) (d.elapsed 1)
        (d.hitAt 1 1) (d.hitAt 1 2) (d.elapsed 2))
      1 (e 2) (e 3) p (Num.narrow h k (e 1) (q 1) (q 2) (e 2) p)
  intro w o b a z d h u
  exact u.1.narrow_paid h u.2

theorem no_pairs_left : removeTags afterBends narrowTags = [] := by decide +kernel

theorem last_pairs : TileRoutes afterBends := by
  apply narrow_routes.remove
  rw [no_pairs_left]
  intro k h
  exact (List.not_mem_nil h).elim

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem triples_suffice (q : TileRoutes afterRibbonTriples) :
    Target := after_bends_suffice last_pairs q

end
end CubicHP.Ratio
