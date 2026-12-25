module

public import CubicHP.TrackExchangeTags

/-! Read relative H times and compute the exchange path. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

variable {U : Type} {x : U → Bits} {w : U → Word} {a z j r : U → ℕ}

theorem hitAt_time (i : Input x w) (t v : Index) (o b : Bool) (m : Num x a)
    (k : Num x j) (p : Num x r) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).hitAt (j u) (r u)) := by
  have q := base_time (z := z) i t v o b m
  exact (elapsed_time (z := z) i t v o b m k).add
    (delayAt_time i o (tableFor t v o).2.2 (q.add k) p)

theorem exchange_routes : TileRoutes [100,101,161] := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.finish d.exchangePlan false,?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have r (k : ℕ) := hitAt_time (z := z) i t v o b m (Num.lit _ 1) (Num.lit _ k)
    exact board.finish (f := fun u => (Job.mk (g u) t v o b (a u) (z u)).exchangePlan)
      false p (Num.exchange (e 1) (r 1) (r 2) (e 2) p)
  intro w o b a z d h u
  exact u.1.exchange_paid h u.2

def removeTags (ks done : List ℕ) := ks.filter (fun k => !done.contains k)

theorem TileRoutes.remove {ks done : List ℕ} (v : TileRoutes done)
    (p : TileRoutes (removeTags ks done)) : TileRoutes ks := by
  intro k l
  by_cases e : k ∈ done
  · exact v k e
  exact p k (List.mem_filter.mpr ⟨l,by simpa using e⟩)

def afterExchange := removeTags afterBox [100,101,161]
def paddedPairs := removeTags flexible [100,101,161]

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_exchange_suffice (p : TileRoutes afterExchange) (q : TileRoutes triples)
    (r : TileRoutes paddedPairs) : Target :=
  after_box_suffice (exchange_routes.remove p) q (exchange_routes.remove r)

end
end CubicHP.Ratio
