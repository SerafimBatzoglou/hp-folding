module

public import HP3D.CompactFourLine

/-! Pair the two tangent estimates with the exact 116 slot products. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)
open Paired (payment items Item payment_lower)

def near (z : ℕ → ℝ) (i j : ℕ) (a b θ : ℝ) :=
  payment z i j a b (low z i θ) (high z i (θ+3/50)) items

theorem near_lower {z : ℕ → ℝ} {i j : ℕ} {a b θ : ℝ} (p : ∀ l, 0 ≤ z l)
    (q : Range (observe z)) (d : Data z i) (e : Paired.Data z j)
    (u : Slot.End z i j) (r : Merge.Counts z j i) (t : Slot.Data z j)
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ z 2+z 4) (bv : b ≤ 1-(z 2+z 4))
    (v : z 4 ≤ 3/40) (k : 0 ≤ θ) :
    near z i j a b θ ≤ Credits.sum z (items.map (Item.row i j))/8 := by
  have w : z 3 ≤ 1/2 := by
    linarith only [show z 2+z 3 ≤ 1 from q.starts,show z 1+z 3 ≤ z 2 from q.blocks,p 1]
  have s : z 4 ≤ 2*z 3 := q.supply
  apply payment_lower items p an bn (av.trans_eq t.mass) (bv.trans r.blank)
  · apply line (p _) (p _) _ _ _ _ (p _) v (p _) w k
    · unfold Merge.loss
      linarith only [d.low]
    · linarith only [t.emptyB]
    · linarith only [s,p (i+61),u.loss0]
    linarith only [u.uv,u.lossV]
  apply line (p _) (p _) _ _ _ _ (p _) v (p _) w (by linarith only [k])
  · linarith only [d.high]
  · linarith only [e.otherB]
  · linarith only [s,p (i+61)]
  linarith only [u.uv,p 4]

end Four

end
end HP3D.Profile.Compact
