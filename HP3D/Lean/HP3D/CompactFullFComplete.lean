module

public import HP3D.CompactFullFClose
public import HP3D.CompactVertexFComplete

/-! The original score comparison on the whole of band F for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullF
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planF.a ≤ col P 2)
    (r : col P 2 ≤ Six.planF.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planF.a = 47/100 by norm_num [Six.planF],
    show Six.planF.b = 11/20 by norm_num [Six.planF]] at t
  have h : 0 ≤ VertexF.expansion (col P) := by
    obtain ⟨l,r⟩ := Pattern.rates_bound t true 0
    exact FullFEnd.lower f t u l r
  rw [VertexF.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyF Six.estimatesF f d q l r v true))

end FullF
end
end HP3D.Profile.Compact
