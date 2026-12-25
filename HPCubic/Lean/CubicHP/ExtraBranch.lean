module

public import CubicHP.ExtraTime
public import CubicHP.Extra.All

/-! All seven ascending single families, with their orientation,
selector and machine bounds supplied by the earlier reductions. -/
@[expose] public section
namespace CubicHP.Ratio

theorem Single.extra_solved : Single.Solved .extra :=
  Single.extra_of_atlas Elastic.Extra.book_ok

theorem singles_solved : ∀ s, Single.Solved s :=
  Single.all_of_five Single.tip_solved Single.extra_solved Single.boost_solved
    Single.unit_solved Single.eight_solved

theorem doubles_and_circular (doubles : Double.Solved) (circular : CircularWalk) :
    Target :=
  one_suffices Single.extra_solved doubles circular

end CubicHP.Ratio
