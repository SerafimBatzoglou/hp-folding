module

public import HP3D.CompactFullA0Close
public import HP3D.CompactFullA1Close
public import HP3D.CompactVertexAComplete

/-! The original score comparison on the whole of band A for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullA
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planA.a ≤ col P 2)
    (r : col P 2 ≤ Six.planA.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planA.a = 41/250 by norm_num [Six.planA],
    show Six.planA.b = 187/1000 by norm_num [Six.planA]] at t
  have h : 0 ≤ VertexA.expansion (col P) := by
    rcases Pattern.partition t false 0 with ⟨l,r⟩|⟨l,r⟩
    · exact FullA0End.lower f t u l r
    exact FullA1End.lower f t u l r
  rw [VertexA.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyA Six.estimatesA f d q l r v true))

end FullA
end
end HP3D.Profile.Compact
