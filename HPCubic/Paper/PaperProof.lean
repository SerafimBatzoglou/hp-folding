import CubicHP

/- A second assembly of the existing proof objects, matching the manuscript.
   Both inequalities use the same price and hold for the same algorithms. -/
set_option autoImplicit false
namespace CubicHP.Ratio.Paper
open Frontier.Interval.Edit

theorem two : TileRoutes pairs :=
  box_route.insert (exchange_routes.remove (pair_routes.remove
    (return_routes.remove (notch_routes.remove (direct_routes.remove
      (hook_routes.remove (higher_routes.remove (bridge_routes.remove
        (ribbon_pairs.remove (bend_routes.remove (double_routes.remove last_pairs)))))))))))

theorem three : TileRoutes triples := ribbon_triples.remove final_triples
theorem flex : TileRoutes flexible := exchange_routes.remove padded_routes
theorem completeTiles : TileRoutes fixedCodes := (two.append three).append flex
theorem compact : CompactRoutes := completeTiles.all.all.all

theorem tracks : CanonicalReady :=
  ((families long_routes compact).core.other.all.localRoutes.compile calendars).canonical

theorem circular : CircularWalk :=
  tracks.tracks.draw.build.build.build.build.build.program.walk

theorem paired :
    ∃ m c : Solver, Timed m ∧ Timed c ∧ ∀ w, 25000000 ≤ minority w →
    ∃ d V P : ℕ, 3 * minority w ≤ 3*d+P+10*V+2 ∧
      3*(minority w+d)+V ≤ 2*((m w).score+2424) ∧
      (15921*minority w ≤ 10000*((c w).score+232) ∨ 500*P ≤ 500*54 + 579*minority w) := by
  obtain ⟨m,mp,h⟩ := mixed_solved
  obtain ⟨c,cp,g⟩ := circular
  refine ⟨m,c,mp.timed,cp.timed,?_⟩
  intro w k
  change cutoff ≤ minority w at k
  let a := LocalPlan.plans w
  have earned : 3*(minority w+Circle.height w (a.cut w))+a.payment w ≤
      2*((m w).score+2424) := by
    apply (LocalPlan.earned k).trans
    have hm := h w k
    omega
  have valid : a.Valid w :=
    ⟨Double.valid (Suffix.left w) (LocalPlan.decisions_valid w).1,
      Double.valid (Suffix.right w) (LocalPlan.decisions_valid w).2⟩
  have drawn := a.drawn w valid earned
  refine ⟨Circle.height w (a.cut w),a.payment w,a.price w,?_,earned,?_⟩
  · have f := Mixed.charge drawn.first
    have s := Mixed.charge drawn.second
    have e := drawn.partition
    unfold Mixed.Plans.price Mixed.Plans.payment
    omega
  · obtain ⟨b,hb⟩ := g w k
    by_cases ample : 15921 * minority w ≤ 10000 * ((c w).score +232)
    · exact Or.inl ample
    · exact Or.inr (price_cap (Bands.prices hb.physical (Bands.row_tables b) hb.graph ample))

theorem verified : ∃ solve : Solver, Timed solve ∧
    ∀ w, 199*optimum w ≤ 500*(solve w).score :=
  against_optimum.mp (walks_suffice mixed_solved circular)

#print axioms paired
#print axioms verified
#print axioms exact_fixed
end CubicHP.Ratio.Paper
