module

public import HP3D.CompactMergeScan

/-! One eighth matches suffice with the two original strip offers and the physical sheet. -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor
open Finset
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open Local.Batch.Quotient (observe)

theorem compare {z : Stats} (r : Range z) (s : z.offer 1 < z.target)
    (p : z.offer 2 < z.target) (v : 1/8 ≤ z.v)
    {n m u w : ℝ} (order : m ≤ n) (mn : n ≤ 2*m) (x : n ≤ z.x)
    (l : n-m ≤ u) (h : 0 ≤ w) (un : u ≤ n) (wm : w ≤ m)
    (U : u ≤ z.R) (W : w ≤ z.R) (uv : u ≤ z.v) (wv : w ≤ z.v) :
    0 ≤ gap z n m u w (J n m u w z.v) (surplus u w z.v) := by
  rw [J,abs_of_nonneg (sub_nonneg.mpr order)]
  exact (eligible r.blocks r.starts r.supply r.longs v s.le p.le order mn x l h un wm U W uv wv).bound

theorem cutoff {p : ArcId → ℝ} (h : Flow p)
    (s : (observe (col p)).offer 1 < (observe (col p)).target)
    (a : (observe (col p)).offer 2 < (observe (col p)).target)
    (v : 1/8 ≤ col p 4) :
    (observe (col p)).target ≤ score (col p) := by
  have cap : 500*col p 1 ≤ 73 := by
    have b : col p 1+col p 4 < 271/1000 := h.range.long_cap a
    linarith only [v,b]
  apply sub_nonneg.mp
  refine le_trans ?_ (lower h cap)
  have L := forward h
  have R := reverse h
  obtain ⟨n,m,_,_,u,w⟩ := Run.identities h
  obtain ⟨d,e,_⟩ := Run.recovered h
  rcases le_total (col p 315) (col p 29) with l|l
  · exact compare h.range s a v l L.twice
      (show col p 29 ≤ col p 1 by linarith only [n,(h.unit 26).1])
      L.unpaired (h.unit 347).1 (sub_nonneg.mp d) (sub_nonneg.mp e) L.runs R.runs u w
  rw [symmetric_gap,J_swap,surplus_swap]
  exact compare h.range s a v l R.twice
    (show col p 315 ≤ col p 1 by linarith only [m,(h.unit 312).1])
    R.unpaired (h.unit 61).1 (sub_nonneg.mp e) (sub_nonneg.mp d) R.runs L.runs w u

def Remaining := ∀ p : ArcId → ℝ, Flow p → DomainLeft (observe (col p)) →
  col p 4 < 1/8 → (observe (col p)).target ≤ score (col p)

theorem residual (r : Remaining) : Residual := by
  intro p h z
  rcases lt_or_ge (col p 4) (1/8) with t|t
  · exact r p h z t
  exact cutoff h (z.miss 1 (by decide +kernel)) (z.miss 2 (by decide +kernel)) t

open Runs.Strip.Detour.Library

theorem after_merge (s : Verified (Train.bill .steep))
    (p : Verified Dense.basic) (w : ∀ i ∈ pending, Affine.Paid i) (r : Remaining) :
    ThreeQuarters :=
  after_cutoff s p w (residual r)

end
end HP3D.Profile.Compact.Merge
