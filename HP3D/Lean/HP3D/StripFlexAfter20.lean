module

public import HP3D.StripFlexAfter2
public import HP3D.StripFlex20Paid

/-! Apply the completed certificate for offer 20. -/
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

theorem paid20 : Affine.Paid 20 :=
  invoice rfl W20.paid.cert

theorem fold20 :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
      (Affine.invoice 20).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C :=
  Affine.finite_fold rfl paid20

theorem after_20 (s : Proved .steep) : ThreeQuarters :=
  after_2 s W20.paid

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
