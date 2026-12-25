module

public import HP3D.StripFlexAfter19
public import HP3D.StripFlex6Paid

/-! Apply the completed certificate for six. -/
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

theorem paid6 : Affine.Paid 6 :=
  invoice rfl W6.paid.cert

theorem fold6 :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (HP3D.budget D a) p,
      (Affine.invoice 6).raw (flags a) ≤
        200 * ((u.route.toRoute.walk u.span).score : ℤ) + C :=
  Affine.finite_fold rfl (paid6)

theorem after_6 (s : Proved .steep) (p : Proved .plain) (f : Proved .five)
    (k : Proved .twenty) : ThreeQuarters :=
  after_19 s p f W6.paid k

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
