module

public import HP3D.CompactScanGoal
public import HP3D.CompactFullAComplete
public import HP3D.CompactFullCComplete
public import HP3D.CompactVertexDComplete
public import HP3D.CompactVertexEComplete
public import HP3D.CompactVertexFComplete
public import HP3D.CompactVertexGComplete

/-! Close all small-match bands and both larger-match bands below the mean loss split. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Scan
open Local.Batch.Quotient (observe)
open Runs.Strip.Detour.Library

theorem complete : Links :=
  ⟨VertexA.complete,VertexC.complete,VertexD.complete,VertexE.complete,
   VertexF.complete,VertexG.complete⟩

def Above (b : ℝ) := ∀ P : ArcId → ℝ, Flow P → DomainLeft (observe (col P)) →
  1/200 < col P 4 → col P 4 < 1/20 → Clear.Interior (observe (col P)) →
  b < col P 2 → (observe (col P)).target ≤ score (col P)

theorem after_ac (s : Verified (Train.bill .steep)) (p : Verified Dense.basic)
    (w : ∀ i ∈ pending, Affine.Paid i) (r : Above (350/1000)) : ThreeQuarters := by
  apply after_tables s p w complete
  intro P f d u v q g
  rcases g with l|l
  · exact FullA.complete f d q q.lower.le l.le u.le v.le
  rcases le_or_gt (col P 2) (350/1000) with b|b
  · have a : 325/1000 ≤ col P 2 := by linarith only [l]
    exact FullC.complete f d q a b u.le v.le
  exact r P f d u v q b

end Scan
end
end HP3D.Profile.Compact
