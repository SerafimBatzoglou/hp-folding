module

public import HP3D.StripFlexAfter6
public import HP3D.StripFlex5Paid

/-! Apply the completed certificate for five. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

theorem paid5 : Affine.Paid 5 :=
  invoice rfl W5.paid.cert

theorem fold5 :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
      (Affine.invoice 5).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C :=
  Affine.finite_fold rfl (paid5)

theorem after_5 (s : Proved .steep) (p : Proved .plain) (k : Proved .twenty) : ThreeQuarters :=
  after_6 s p W5.paid k

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
