module

public import CubicHP.TrackRibbon152

/-! Discharge both two- and three-gap recipes with stretched edges. -/
@[expose] public section
namespace CubicHP.Ratio
noncomputable section
namespace Frontier.Interval.Edit

def ribbonPairs := [92,94,95,96,97]
def ribbonTriples := [152,154]

theorem ribbon_pairs : TileRoutes ribbonPairs := by
  intro k h
  simp only [ribbonPairs,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  exacts [route92,route94,route95,route96,route97]

theorem ribbon_triples : TileRoutes ribbonTriples := by
  intro k h
  simp only [ribbonTriples,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  exacts [route152,route154]

def afterRibbon := removeTags afterBridge ribbonPairs
def afterRibbonTriples := removeTags triples ribbonTriples

theorem ribbon_count : afterRibbon.length = 12 ∧ afterRibbonTriples.length = 9 := by
  decide +kernel

end Frontier.Interval.Edit

open Frontier.Interval.Edit in
theorem after_ribbon_suffice (p : TileRoutes afterRibbon) (q : TileRoutes afterRibbonTriples) :
    Target := after_bridge_suffice (ribbon_pairs.remove p) (ribbon_triples.remove q)

end
end CubicHP.Ratio
