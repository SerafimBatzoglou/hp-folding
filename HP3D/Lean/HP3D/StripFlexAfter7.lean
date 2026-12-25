module

public import HP3D.StripFlexAfterBurst
public import HP3D.StripFlex7Paid

/-! Apply the completed certificate for seven. -/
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

theorem paid7 : Affine.Paid 7 :=
  invoice rfl W7.paid.cert

theorem fold7 :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
      (Affine.invoice 7).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C :=
  Affine.finite_fold rfl (paid7)

theorem after_7 (s : Proved .steep) (p : Proved .plain) (f : Proved .five)
    (g : Proved .six) (j : Proved .nineteen) (k : Proved .twenty) : ThreeQuarters :=
  after_burst s p f g W7.paid j k

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
