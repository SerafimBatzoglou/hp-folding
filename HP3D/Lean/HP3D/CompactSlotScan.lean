module

public import HP3D.CompactSlotPrices

/-! The lower estimate for a single orientation of the sheet with the slot correction. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Local.Batch.Quotient (observe)

def side (K g r v x n m u w S T c' y' O' s I' : ℝ) :=
  let μ := g+v
  let B := 1-μ
  let t := μ-r
  9/4*((x-n)*(t+T+B*y')+n*c') + 1/2*t*((n+s)*m+u*w) +
    ((B-r+S)*m+B*O')*(K*n+u) +
    (g-r-n)*(5/4*(n-u)*I'+6/5*s*w) + w*((1-x)*(g-x-v)-μ*(n-u))

def scan (z : ℕ → ℝ) (i j : ℕ) (K : ℝ) :=
  side K (z 2) (z 3) (z 4) (z 1) (z (i+29)) (z (j+29)) (z (i+61)) (z (j+61))
    (Merge.loss z i) (Merge.loss z j) (z (j+31)) (z (j+64)) (z (j+39)+z (j+40))
    (z (i+29)-z (i+42)) (z (j+42))

theorem lower_scan {z : ℕ → ℝ} {i j : ℕ} {K : ℝ}
    (p : ∀ l, 0 ≤ z l) (r : Range (observe z)) (a : Data z i) (b : Data z j)
    (d : Merge.Counts z i j) (e : Merge.Counts z j i)
    (n : z 1 = z (i+29)+z (i+26)) (m : z 1 = z (j+29)+z (j+26))
    (u : z (i+61) ≤ z (i+29)) (k : 59/20 ≤ K) (cap : K ≤ 7/2-3/2*z 1*(1+(z 2+z 4))) :
    scan z i j K ≤ block z i j := by
  have g := mul_le_mul_of_nonneg_right d.blank (p (j+64))
  obtain ⟨h,l⟩ := prices p a b d (by linarith only [p (i+26),n])
    (by linarith only [p (j+26),m]) cap
  have s := prices_end p d e u k l
  have t := Merge.singles_lower p r d e u
  dsimp only [scan,side,block]
  rw [show z (i+29)-z (i+42) = z (i+30) by linarith only [a.partI],
    show z 1-z (i+29) = z (i+26) by linarith only [n],
    show z 2+z 4-z 3+Merge.loss z j = z (j+27) by unfold Merge.loss; ring]
  apply add_le_add _ t
  apply add_le_add _ s
  apply add_le_add
  · apply add_le_add
    · exact mul_le_mul_of_nonneg_left (add_le_add
        (mul_le_mul_of_nonneg_left (add_le_add le_rfl g) (p _)) le_rfl) (by norm_num)
    have w := mul_le_mul d.tail e.tail (p _) (p _)
    exact mul_le_mul (mul_le_mul_of_nonneg_left d.right (by norm_num))
      (add_le_add le_rfl w)
      (add_nonneg (mul_nonneg (add_nonneg (p _) (p _)) (p _)) (mul_nonneg (p _) (p _)))
      (mul_nonneg (by norm_num) (p _))
  have c := add_le_add (mul_le_mul_of_nonneg_right d.separated (p (j+29)))
    (mul_le_mul_of_nonneg_right d.blank (add_nonneg (p (j+39)) (p (j+40))))
  exact mul_le_mul c h (add_nonneg (mul_nonneg (by linarith only [k]) (p _)) (p _))
    (add_nonneg (mul_nonneg (p _) (p _)) (mul_nonneg (p _) (add_nonneg (p _) (p _))))

end Slot

end
end HP3D.Profile.Compact
