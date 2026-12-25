module
public import Ratio.Mobile
public import Ratio.Compile

/-! Only the score certificates remain in this interface. -/
@[expose] public section
namespace Ratio.Pack

variable {α β : Type} [Fintype α]

theorem mobile_suffices {A : Profiles mobile α} (a : A.Universal)
    {B : Profiles mobile β} (layers : B.Layers) (check : layers.Check ShortPlan) :
    TwoThirds :=
  compile_profiles lift geometry a layers check

theorem one_case {w : Flags} {s : ℕ} (h : mobile.Accept 0 w s)
    (le : 2 * upper w ≤ 3 * s) : ShortPlan w :=
  lift.short geometry h le

theorem reverse_case {w : Flags} {s : ℕ} (h : mobile.Accept 0 w.reverse s)
    (le : 2 * upper w ≤ 3 * s) : ShortPlan w :=
  lift.short_reverse geometry h le

end Ratio.Pack
