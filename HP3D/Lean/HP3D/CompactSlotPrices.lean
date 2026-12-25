module

public import HP3D.CompactSlotBase

/-! Sharper bounds on both signed brackets using the actual positive mass and the unmatched rate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

variable {z : ℕ → ℝ} {i j : ℕ} {K : ℝ}

theorem prices (p : ∀ l, 0 ≤ z l) (a : Data z i) (b : Data z j)
    (d : Merge.Counts z i j) (n : z (i+29) ≤ z 1) (m : z (j+29) ≤ z 1)
    (cap : K ≤ 7/2-3/2*z 1*(1+(z 2+z 4))) :
    K*z (i+29)+z (i+61) ≤ F z i j ∧
    (K-1/2)*z (i+30)+5/4*z (i+60) ≤ H z i j := by
  have s : z (i+30) ≤ z (i+29) := by linarith only [a.partI,p (i+42)]
  have ns := mul_le_mul s m (p _) (p _)
  have nm := mul_le_mul_of_nonneg_left m (p (i+29))
  have sm := mul_le_mul_of_nonneg_left m (p (i+30))
  have x := mul_le_mul_of_nonneg_left n (p (i+29))
  have y := mul_le_mul_of_nonneg_left n (p (i+30))
  have u := add_nonneg (p 2) (p 4)
  unfold F H
  rw [← a.mass,← b.mass]
  constructor
  · linarith only [mul_le_mul_of_nonneg_right cap (p (i+29)),ns,nm,d.split,
      mul_le_mul_of_nonneg_right x u,mul_le_mul_of_nonneg_right nm u]
  linarith only [mul_le_mul_of_nonneg_right cap (p (i+30)),sm,
    mul_le_mul_of_nonneg_right y u,mul_le_mul_of_nonneg_right sm u]

theorem prices_end (p : ∀ l, 0 ≤ z l) (a : Merge.Counts z i j) (b : Merge.Counts z j i)
    (d : z (i+61) ≤ z (i+29))
    (k : 59/20 ≤ K) (t : (K-1/2)*z (i+30)+5/4*z (i+60) ≤ H z i j) :
    (z 2-z 3-z (i+29))*(5/4*(z (i+29)-z (i+61))*z (j+42)+6/5*z (i+30)*z (j+61)) ≤
      z (i+43)*z (j+42)*H z i j := by
  have u : 5/4*(z (i+29)-z (i+61))+6/5*z (i+30) ≤ H z i j := by
    linarith only [mul_le_mul_of_nonneg_right k (p (i+30)),t,a.split]
  have r := mul_le_mul_of_nonneg_right u (p (j+42))
  have s := mul_le_mul_of_nonneg_left b.tail
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 6/5) (p (i+30)))
  have w : 5/4*(z (i+29)-z (i+61))*z (j+42)+6/5*z (i+30)*z (j+61) ≤
      z (j+42)*H z i j := by linarith only [r,s]
  have e : 0 ≤ 5/4*(z (i+29)-z (i+61))*z (j+42)+6/5*z (i+30)*z (j+61) :=
    add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr d)) (p _))
      (mul_nonneg (mul_nonneg (by norm_num) (p _)) (p _))
  rw [mul_assoc (z (i+43))]
  exact mul_le_mul a.outside w e (p _)

end Slot

end
end HP3D.Profile.Compact
