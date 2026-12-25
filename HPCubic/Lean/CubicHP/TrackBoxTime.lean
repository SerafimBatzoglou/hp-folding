module

public import CubicHP.TrackBoxClock

/-! Polynomial time for the original-marker clock and the stretched cube. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

variable {U : Type} {x : U → Bits} {u j : U → ℕ}

theorem Cost.Num.boxPath (m : Num x u) (p : Num x j) :
    Location x (fun v => Board.boxPath (u v) (j v)) := by
  apply (p.lt m).loc
  · exact (p.cmp (Num.div m (Num.lit _ 2))).loc
      (.xyz (.const _ 0) (.const _ 0) p.signed.neg)
      (.xyz (.const _ 0) (.const _ 1) ((p.signed.sub m.signed).sub (.const _ 1)))
  exact Num.lookupLoc (p.sub m) Board.boxPoints (0,0,0) (fun q _ => q) (fun q => .const _ q)

namespace Frontier.Interval.Edit
open Bands

theorem elapsed_time {w : U → Word} {a z : U → ℕ} (i : Input x w)
    (t v : Index) (o b : Bool) (m : Num x a) (k : Num x j) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).elapsed (j u)) := by
  have q := base_time (z := z) i t v o b m
  exact (start_time i o (tableFor t v o).2.2 (q.add k)).sub
    (start_time i o (tableFor t v o).2.2 q)

theorem box_route : TileRoute 123 := by
  intro t v
  refine ⟨fun w o b a z => Board.boxPath ((Job.mk w t v o b a z).elapsed 1),?_,?_⟩
  · intro W y g i o b a z j m n p
    exact Num.boxPath (elapsed_time (z := z) i t v o b m (Num.lit _ 1)) p
  intro w o b a z d h c
  exact h.box_paid c.1 c.2

theorem TileRoute.insert {ks : List ℕ} {k : ℕ} (v : TileRoute k)
    (p : TileRoutes (ks.erase k)) : TileRoutes ks := by
  intro j a
  by_cases e : j = k
  · exact e.symm ▸ v
  exact p j ((List.mem_erase_of_ne e).mpr a)

def afterBox := pairs.erase 123

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_box_suffice (p : TileRoutes afterBox) (q : TileRoutes triples)
    (r : TileRoutes flexible) : Target :=
  tile_cases_suffice (box_route.insert p) q r

end
end CubicHP.Ratio
