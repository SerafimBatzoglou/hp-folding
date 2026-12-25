module

public import HP3D.CompactPairedRows

/-! Price the 116 slot products at two tangents using the merger loss of the current scan. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

variable {z : ℕ → ℝ} {i j : ℕ} {a b : ℝ}

def tangent (θ D v : ℝ) := (2*D-v)*θ-θ*θ-v/40

theorem line {x y θ D v : ℝ} (p : 0 ≤ x) (q : 0 ≤ y) (m : D-v ≤ x)
    (n : D ≤ y) (w : 0 ≤ v) (t : v ≤ 1/10) (k : 1/10 ≤ θ) :
    tangent θ D v ≤ x*y := by
  unfold tangent
  rcases le_total v D with e|e
  · have l := mul_le_mul m n (w.trans e) p
    have u := mul_le_mul_of_nonneg_left t w
    linarith only [l,u,sq_nonneg (D-v/2-θ)]
  have h : 0 ≤ θ := by linarith only [k]
  have l := mul_le_mul_of_nonneg_right (show 2*D-v ≤ θ by linarith only [e,t,k]) h
  linarith only [l,mul_nonneg p q,w]

def low (z : ℕ → ℝ) (i : ℕ) (θ : ℝ) :=
  tangent θ (1-z 2-2*z 3) (z 4-Merge.loss z i)

def high (z : ℕ → ℝ) (i : ℕ) (θ : ℝ) :=
  tangent θ (1-z 2-z 3) (z 4-Merge.loss z i)

def near (z : ℕ → ℝ) (i j : ℕ) (a b θ φ : ℝ) :=
  payment z i j a b (low z i θ) (high z i φ) items

theorem near_lower (p : ∀ l, 0 ≤ z l) (d : Data z i) (e : Data z j)
    (l : Merge.Counts z i j) (r : Merge.Counts z j i) (s : Slot.Data z i) (t : Slot.Data z j)
    (an : 0 ≤ a) (bn : 0 ≤ b) (av : a ≤ z 2+z 4) (bv : b ≤ 1-(z 2+z 4))
    (v : z 4 ≤ 1/10) {θ φ : ℝ} (k : 1/10 ≤ θ) (h : 1/10 ≤ φ) :
    near z i j a b θ φ ≤ Credits.sum z (items.map (Item.row i j))/8 := by
  have w : 0 ≤ z 4-Merge.loss z i := by
    unfold Merge.loss
    linarith only [s.mergers]
  have u : z 4-Merge.loss z i ≤ 1/10 := by
    unfold Merge.loss
    linarith only [v,l.pairs]
  apply payment_lower items p an bn (av.trans_eq t.mass) (bv.trans r.blank)
  · apply line (p _) (p _) _ _ w u k
    · unfold Merge.loss
      linarith only [d.pairA]
    linarith only [t.emptyB]
  apply line (p _) (p _) _ _ w u h
  · unfold Merge.loss
    linarith only [d.pairB]
  linarith only [e.otherB]

end Paired

end
end HP3D.Profile.Compact
