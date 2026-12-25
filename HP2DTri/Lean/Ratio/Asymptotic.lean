module
public import Ratio.AllRate
public import Ratio.TimedRate

/-! The unconditional all-length result, including the cost of output. -/
@[expose] public section
namespace Ratio

theorem large_unconditional : LargeResult :=
  Policy.Sufficient.all (D := Lanes.profiles.policy Pack.lift Pack.geometry Lanes.certificateA)
    (Lanes.profiles.selected Pack.lift Pack.geometry Lanes.certificateA)

end Ratio
