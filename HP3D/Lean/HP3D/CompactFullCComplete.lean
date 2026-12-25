module

public import HP3D.CompactFullCClose
public import HP3D.CompactVertexCComplete

/-! The original score comparison on the whole of band C for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullC
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planC.a ≤ col P 2)
    (r : col P 2 ≤ Six.planC.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planC.a = 13/40 by norm_num [Six.planC],
    show Six.planC.b = 7/20 by norm_num [Six.planC]] at t
  have h : 0 ≤ VertexC.expansion (col P) := by
    obtain ⟨l,r⟩ := Pattern.rates_bound t true 0
    exact FullCEnd.lower f t u l r
  rw [VertexC.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyC Six.estimatesC f d q l r v true))

end FullC
end
end HP3D.Profile.Compact
