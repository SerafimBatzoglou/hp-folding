module

public import HP3D.CompactPairedLevels

/-! Retain both position-42 counts in the 77-term scan estimate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Paired

open Local.Batch.Quotient (observe)

def core (z : ℕ → ℝ) (i j : ℕ) (K : ℝ) :=
  let μ := z 2+z 4
  let t := μ-z 3
  let B := 1-μ
  let n := z (i+29)
  let m := z (j+29)
  let s := z (i+30)
  let u := z (i+61)
  let w := z (j+61)
  let I := z (i+42)
  let J := z (j+42)
  9/4*((z 1-n)*(t+Merge.loss z j+B*z (j+64))+n*z (j+31))
    + 1/2*t*((n+s)*m+I*J)
    + ((B-z 3+Merge.loss z i)*m+B*(z (j+39)+z (j+40)))*(K*n+u)
    + Z z i*J*((K-1/2)*s+5/4*(I-u))
    + w*((1-z 1)*(z 2-z 1-z 4)-μ*(n-u))

theorem core_price {z : ℕ → ℝ} {i j : ℕ} {K : ℝ}
    (p : ∀ l, 0 ≤ z l) (r : Range (observe z)) (d : Data z i)
    (a : Slot.Data z i) (b : Slot.Data z j) (l : Merge.Counts z i j) (q : Merge.Counts z j i)
    (n : z 1 = z (i+29)+z (i+26)) (m : z 1 = z (j+29)+z (j+26))
    (u : z (i+61) ≤ z (i+29)) (k : 0 ≤ K) (cap : K ≤ 7/2-3/2*z 1*(1+(z 2+z 4))) :
    core z i j K ≤ Slot.block z i j := by
  have g := mul_le_mul_of_nonneg_right l.blank (p (j+64))
  obtain ⟨h,t⟩ := Slot.prices p a b l (by linarith only [p (i+26),n])
    (by linarith only [p (j+26),m]) cap
  dsimp only [core,Slot.block]
  rw [show z (i+42)-z (i+61) = z (i+60) by linarith only [d.paid],
    d.safe,show z 1-z (i+29) = z (i+26) by linarith only [n],
    show z 2+z 4-z 3+Merge.loss z j = z (j+27) by unfold Merge.loss; ring]
  apply add_le_add _ (Merge.singles_lower p r l q u)
  apply add_le_add _ (mul_le_mul_of_nonneg_left t (mul_nonneg (p _) (p _)))
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (p _)) le_rfl) (by norm_num)
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left l.right (by norm_num))
      (add_nonneg (mul_nonneg (add_nonneg (p _) (p _)) (p _)) (mul_nonneg (p _) (p _)))
  have c := add_le_add (mul_le_mul_of_nonneg_right l.separated (p (j+29)))
    (mul_le_mul_of_nonneg_right l.blank (add_nonneg (p (j+39)) (p (j+40))))
  exact mul_le_mul c h (add_nonneg (mul_nonneg k (p _)) (p _))
    (add_nonneg (mul_nonneg (p _) (p _)) (mul_nonneg (p _) (add_nonneg (p _) (p _))))

end Paired

end
end HP3D.Profile.Compact
