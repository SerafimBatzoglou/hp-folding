module

public import HP3D.CompactMiddleGoal
public import HP3D.CompactNarrowACert
public import HP3D.CompactNarrowBCert

/-! Remove the exception for offer 32. Only the original shortfall regime remains. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Narrow
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

theorem covered {p : ArcId → ℝ} (h : Flow p) (d : DomainLeft (observe (col p)))
    (hit : (observe (col p)).target ≤ (observe (col p)).offer 32)
    (v : col p 4 ≤ 1/20) (g : col p 2 ≤ 204/1000) :
    (observe (col p)).target ≤ score (col p) := by
  have lo : 157/1000 ≤ col p 2 := by
    have a : 157417/1000000 + 1493/10000*(col p 1+col p 4) < col p 2 := d.floor
    linarith only [a,(h.unit 1).1,(h.unit 4).1]
  rcases le_total (col p 2) (173/1000) with u|t
  · exact NarrowA.solved h d hit v lo u
  exact NarrowB.solved h d hit v t g

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/20 → Clear.Interior (observe (col p)) →
  (col p 2 < 190/1000 ∨ 325/1000 < col p 2) →
  (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Middle.Remaining := by
  intro p h d v t
  rcases t with ⟨q,g⟩ | ⟨g,_,hit⟩
  · exact r p h d v q g
  exact covered h d hit v.le g.le

theorem after_exception (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) : ThreeQuarters :=
  Middle.after_middle s p w (residual r)

end Narrow

end
end HP3D.Profile.Compact
