module

public import HP3D.CompactFourLossH

/-! Apply both loss bounds and the actual reserved starts in each scan. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)

def core (z : ℕ → ℝ) (i j : ℕ) (a b : ℝ) :=
  let μ := z 2+z 4
  let n := z (i+29)
  let m := z (j+29)
  9/4*((z 1-n)*(μ-z 3+Merge.loss z j+(1-μ)*z (j+64))+n*z (j+31))
    + 1/2*(μ-z (i+31))*((n+z (i+30))*m+z (i+42)*z (j+42))
    + priceF z i j a + priceH z i j b
    + z (j+61)*((1-z 1)*(z 2-z 1-z 4)-μ*(n-z (i+61)))

theorem core_price {z : ℕ → ℝ} {i j : ℕ} {a b : ℝ} (p : ∀ l, 0 ≤ z l)
    (r : Range (observe z)) (d : Data z i) (e : Paired.Data z i)
    (s : Slot.Data z i) (t : Slot.Data z j) (l : Merge.Counts z i j) (q : Merge.Counts z j i)
    (x : Slot.End z i j) (y : Slot.End z j i) (n : z 1 = z (i+29)+z (i+26))
    (av : a ≤ z 2+z 4) (bg : z 2 ≤ b) (v : z 4 ≤ 3/40) :
    core z i j a b ≤ Slot.block z i j := by
  dsimp only [core,Slot.block]
  apply add_le_add _ (Merge.singles_lower p r l q x.un)
  apply add_le_add _ (second p s t e bg v)
  apply add_le_add _ (first p r s t l e x y av)
  rw [show z 1-z (i+29) = z (i+26) by linarith only [n],
    show z 2+z 4-z 3+Merge.loss z j = z (j+27) by unfold Merge.loss; ring,
    show z 2+z 4-z (i+31) = z (i+32) by linarith only [d.starts]]
  apply add_le_add_left
  have g := mul_le_mul_of_nonneg_right l.blank (p (j+64))
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (p _)) le_rfl) (by norm_num)

def side (z : ℕ → ℝ) (i j : ℕ) (a b θ : ℝ) :=
  core z i j a b + extra z i j + near z i j a (37/40-b) θ + 5/4*z (i+44)*z (j+73)

theorem side_lower {z : ℕ → ℝ} {i j : ℕ} {a b θ : ℝ}
    (p : ∀ k, 0 ≤ z k) (r : Range (observe z)) (d : Data z i) (e : Data z j)
    (u : Paired.Data z i) (w : Paired.Data z j) (s : Slot.Data z i) (t : Slot.Data z j)
    (l : Merge.Counts z i j) (q : Merge.Counts z j i) (x : Slot.End z i j) (y : Slot.End z j i)
    (n : z 1 = z (i+29)+z (i+26)) (an : 0 ≤ a) (av : a ≤ z 2+z 4) (bg : z 2 ≤ b)
    (bn : b ≤ 37/40) (v : z 4 ≤ 3/40) (k : 0 ≤ θ) :
    side z i j a b θ ≤ raw z i j :=
  add_le_add (add_le_add (add_le_add
    (core_price p r d u s t l q x y n av bg v) (extra_price p d u w s t l))
    (near_lower p r d w x q t an (sub_nonneg.mpr bn) av (by linarith only [bg,v]) v k))
    (mul_le_mul_of_nonneg_left e.four (mul_nonneg (by norm_num) (p _)))

end Four

end
end HP3D.Profile.Compact
