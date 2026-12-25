module

public import HP3D.StripFlexTarget
public import HP3D.StripBurstPaid
public import HP3D.StripFiniteOffer

/-! The completed BURST payment leaves seven linked strip estimates. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles

namespace Detour.Library

theorem Burst.Witness.finite_fold :
    ∃ D C : ℕ, ∀ a : Gaps, ∃ p : Path, ∃ u : HP3D.Fits (HP3D.body a) (budget D a) p,
      742*(a.length:ℤ) - 1570*Affine.hits Affine.g5 (flags a) + 1340*Affine.hits Affine.r5 (flags a) +
        1530*Affine.hits Affine.t5 (flags a) ≤ 200*((u.route.toRoute.walk u.span).score:ℤ) + C :=
  Affine.burst_finite Burst.Witness.paid

namespace Flex
open Train Burst

namespace Packed
open Burst.Lane HP3D.Wide

theorem after_burst (s : Proved .steep) (p : Proved .plain)
    (f : Proved .five) (g : Proved .six) (h : Proved .seven)
    (j : Proved .nineteen) (k : Proved .twenty) : ThreeQuarters :=
  finish Burst.Witness.paid s p f g h j k

end Packed

end Flex

end Detour.Library
end HP3D.Profile.Runs.Strip
