module

public import HP3D.CompactFullEClose
public import HP3D.CompactVertexEComplete

/-! The original score comparison on the whole of band E for the larger matching rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace FullE
open Local.Batch.Quotient (observe)

theorem complete {P : ArcId → ℝ} (f : Flow P) (d : DomainLeft (observe (col P)))
    (q : Clear.Interior (observe (col P))) (l : Six.planE.a ≤ col P 2)
    (r : col P 2 ≤ Six.planE.b) (u : 1/200 ≤ col P 4) (v : col P 4 ≤ 1/20) :
    (observe (col P)).target ≤ score (col P) := by
  have t := Middle.input f q.short l r q.long v
  rw [show Six.planE.a = 2/5 by norm_num [Six.planE],
    show Six.planE.b = 47/100 by norm_num [Six.planE]] at t
  have h : 0 ≤ VertexE.expansion (col P) := by
    obtain ⟨l,r⟩ := Pattern.rates_bound t true 0
    exact FullEEnd.lower f t u l r
  rw [VertexE.exact_gap f t] at h
  exact sub_nonneg.mp (h.trans (Six.certified Six.readyE Six.estimatesE f d q l r v true))

end FullE
end
end HP3D.Profile.Compact
