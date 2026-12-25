module

public import CubicHP.TrackAdjacentClock

/-! Select retained H's using the actual physical row in polynomial
time. This discharges all remaining optional-dummy tags. -/
@[expose] public section
namespace CubicHP.Ratio
open Slide Cost CubicHP.Machine.Stack
noncomputable section

namespace Frontier.Interval.Edit
open Bands

variable {U : Type} {x : U → Bits} {w : U → Word} {a z j : U → ℕ}

theorem letterAt_time (i : Input x w) (t v : Index) (o b : Bool)
    (m : Num x a) (n : Num x j) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).letterAt (j u)) :=
  (Opt.row_time i o (tableFor t v o).2.2).read id (Writes.input _)
    ((base_time (z := z) i t v o b m).add n)

theorem list_test (m : Num x j) (xs : List ℕ) : Test x (fun u => j u ∈ xs) := by
  induction xs with
  | nil => exact (Test.const _ False).iff fun _ => by simp
  | cons k ys ih => exact ((m.eq (Num.lit _ k)).or ih).iff fun _ => List.mem_cons.symm

theorem usable_test (m : Num x j) : Test x (fun u => Usable (j u)) :=
  (list_test m [2,3,7,13,17]).or ((m.eq (Num.lit _ 5)).or (m.eq (Num.lit _ 15)))

theorem selected_time (i : Input x w) (t v : Index) (o b : Bool)
    (m : Num x a) (n : Num x j) :
    Num x (fun u => (Job.mk (w u) t v o b (a u) (z u)).selected (j u)) := by
  have y := letterAt_time (z := z) i t v o b m n
  have r (k : ℕ) := hitAt_time (z := z) i t v o b m n (Num.lit _ k)
  exact ((y.eq (Num.lit _ 5)).or (y.eq (Num.lit _ 15))).cond (r 2) (r 1)

theorem pair_routes : TileRoutes paired := by
  apply TileRoutes.of_family
  intro t v
  refine ⟨fun w o b a z =>
    let d := Job.mk w t v o b a z
    d.localBoard.finish d.pairPlan false,?_,?_⟩
  · intro W y g i o b a z j m n p
    have board := ((((calendar_time i t v).chosen i).scene i).board o b).part m n
    have e (k : ℕ) := elapsed_time (z := z) i t v o b m (Num.lit _ k)
    have r (k : ℕ) := selected_time (z := z) i t v o b m (Num.lit _ k)
    have y := letterAt_time (z := z) i t v o b m (Num.lit _ 1)
    have c := (usable_test y).cond (r 1) (e 1).succ
    exact board.finish (f := fun u => (Job.mk (g u) t v o b (a u) (z u)).pairPlan)
      false p (Num.adjacent (r 0) (e 1) c (e 2) p)
  intro w o b a z d h u
  exact u.1.pair_paid h u.2

theorem padded_routes : TileRoutes paddedPairs := by
  apply pair_routes.remove
  have x : removeTags paddedPairs paired = [] := by decide +kernel
  rw [x]
  exact fun _ e => False.elim (List.not_mem_nil e)

def afterPairs := removeTags afterExchange paired

theorem remaining_count : afterPairs.length = 41 ∧ triples.length = 11 := by decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_pairs_suffice (p : TileRoutes afterPairs) (q : TileRoutes triples) : Target :=
  after_exchange_suffice (pair_routes.remove p) q padded_routes

end
end CubicHP.Ratio
