module

public import HP3D.SideBudget

/-! Evaluate the four same-face products by splitting disjoint targets. -/
@[expose] public section
namespace HP3D.Profile
open Lower Lower.Slide Finset
open scoped Classical
noncomputable section

open Filter Topology Lower.Patch
namespace Scene

theorem Split.target {p a b : Event} (h : Split p a b) (m : Move) (q : Event) :
    Split (meet m q p) (meet m q a) (meet m q b) := by
  filter_upwards [m.via h] with z u
  simp only [meet,u.1,and_or_left]
  exact ⟨trivial,fun v w => u.2 v.2 w.2⟩

theorem vertical_three (L : Limit) (a b c : Test) :
    prob L (meet below (sees a) (meet below (sees b) (sees c))) =
      Sample.neutral (tripleCost a b c L.rate) := by
  rw [← triple_prob L 0 0]
  apply prob_iff
  filter_upwards [below.combine below] with z e
  unfold meet
  rw [e]; rfl

namespace Run
theorem half_split : Split halfTarget (meet below Mid (sees either))
    (meet below Start Y) := by
  filter_upwards [mid_iff,late_no_head] with z m h
  refine ⟨Iff.rfl,fun a b => h (m.mp a.1).1 ?_⟩
  exact ((signal_and ..).mp b.1).1

theorem full_split : Split fullTarget (meet below (sees third) M)
    (meet below (sees second) T) := by
  filter_upwards with z
  refine ⟨Iff.rfl,fun a b => ?_⟩
  have x := (signal_and ..).mp a.1
  have y := (signal_and ..).mp b.1
  exact (signal_not ..).mp y.2 x.2

def samePrice (r : Rates) (i : Bool) :=
  tripleCost middle middle either r i + tripleCost middle starting Release.safePos r i +
    2*(tripleCost firstD third reserved r i + tripleCost firstD second fresh r i)

theorem same_price (L : Limit) : sameBonus L = Sample.neutral (samePrice L.rate) := by
  rw [sameBonus,halfClaim,fullClaim,(half_split.target below Mid).count L,
    (full_split.target below F).count L]
  unfold Mid Start F M Y T
  simp only [vertical_three,Sample.neutral,samePrice]
  ring

end Run
end Scene
end
end HP3D.Profile
