module

public import HP3D.CompactNarrowGoal
public import HP3D.CompactSidesACert
public import HP3D.CompactSidesBCert

/-! Remove both short-shift intervals from the ordinary comparison. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Sides
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/20 → Clear.Interior (observe (col p)) →
  (col p 2 < 187/1000 ∨ 335/1000 < col p 2) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Narrow.Remaining := by
  intro p h d v q g
  rcases g with a|b
  · rcases lt_or_ge (col p 2) (187/1000) with u|u
    · exact r p h d v q (.inl u)
    exact SidesA.solved h d q v.le u a.le
  have l := b.le
  rcases lt_or_ge (335/1000) (col p 2) with u|u
  · exact r p h d v q (.inr u)
  exact SidesB.solved h d q v.le l u

theorem after_sides (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Narrow.after_exception s p w (residual r)

end Sides

end
end HP3D.Profile.Compact
