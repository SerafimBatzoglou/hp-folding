module

public import HP3D.CompactFullD0Close
public import HP3D.CompactFullD1Close
public import HP3D.CompactVertexDComplete

/-! The original score comparison on the whole of band D for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullD
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planD.a ≤ col P 2)
    (r : col P 2 ≤ Six.planD.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planD.a = 7/20 by norm_num [Six.planD],
    show Six.planD.b = 2/5 by norm_num [Six.planD]] at t
  have h : 0 ≤ VertexD.expansion (col P) := by
    rcases Pattern.partition t true 2 with ⟨l,r⟩|⟨l,r⟩
    · exact FullD0End.lower f t u l r
    exact FullD1End.lower f t u l r
  rw [VertexD.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyD Six.estimatesD f d q l r v true))

end FullD
end
end HP3D.Profile.Compact
