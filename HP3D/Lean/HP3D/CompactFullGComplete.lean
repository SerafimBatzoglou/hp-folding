module

public import HP3D.CompactFullGClose
public import HP3D.CompactVertexGComplete

/-! The original score comparison on the whole of band G for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullG
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planG.a ≤ col P 2)
    (r : col P 2 ≤ Six.planG.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planG.a = 11/20 by norm_num [Six.planG],
    show Six.planG.b = 153/250 by norm_num [Six.planG]] at t
  have h : 0 ≤ VertexG.expansion (col P) := by
    obtain ⟨l,r⟩ := Pattern.rates_bound t false 0
    exact FullGEnd.lower f t u l r
  rw [VertexG.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyG Six.estimatesG f d q l r v true))

end FullG
end
end HP3D.Profile.Compact
