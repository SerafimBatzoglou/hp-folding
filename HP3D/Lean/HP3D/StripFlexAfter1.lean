module

public import HP3D.StripFlexAfter20
public import HP3D.StripFlex1Paid

/-! The STEEP certificate discharges the last hypothesis. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed

theorem fold1 : Base.scoreBound 744 138 145 :=
  Base.from_steep W1.paid

theorem after_1 : ThreeQuarters :=
  after_20 W1.paid

end HP3D.Profile.Runs.Strip.Detour.Library.Flex.Packed
