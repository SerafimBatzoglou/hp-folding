module

public import HP3D.StripFlexAfter7
public import HP3D.StripFlex19Paid

/-! Apply the completed certificate for nineteen. -/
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

theorem paid19 : Affine.Paid 19 :=
  invoice rfl W19.paid.cert

theorem fold19 :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
      (Affine.invoice 19).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C :=
  Affine.finite_fold rfl (paid19)

theorem after_19 (s : Proved .steep) (p : Proved .plain) (f : Proved .five)
    (g : Proved .six) (k : Proved .twenty) : ThreeQuarters :=
  after_7 s p f g W19.paid k

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
