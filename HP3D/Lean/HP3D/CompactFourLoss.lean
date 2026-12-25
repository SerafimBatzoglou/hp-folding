module

public import HP3D.CompactFourLevels

/-! Charge both negative terms in the first bracket against their own multipliers. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

open Local.Batch.Quotient (observe)

def penalty (n s m a : ℝ) := (1-a)*(n+s/2)*m+n*(n+m/2)/4

theorem first_loss {μ n m s a e : ℝ} (u : 0 ≤ μ) (low : a ≤ μ)
    (p : 0 ≤ n) (q : 0 ≤ m) (r : 0 ≤ s) (h : e ≤ 1-μ) :
    e*((n+s/2)*m+μ*n*(n+m/2)) ≤ penalty n s m a := by
  have t : e*μ ≤ 1/4 := by
    linarith only [mul_le_mul_of_nonneg_right h u,sq_nonneg (μ-1/2)]
  have f := mul_le_mul_of_nonneg_right (show e ≤ 1-a by linarith only [low,h])
    (show 0 ≤ (n+s/2)*m by positivity)
  have g := mul_le_mul_of_nonneg_right t (show 0 ≤ n*(n+m/2) by positivity)
  unfold penalty
  linarith only [f,g]

def priceF (z : ℕ → ℝ) (i j : ℕ) (a : ℝ) :=
  let n := z (i+29)
  let m := z (j+29)
  let B := 1-(z 2+z 4)
  let o := z (j+39)+z (j+40)
  ((B-z 3+Merge.loss z i)*m+B*o)*(7/2*n+z (i+61))-(m+o)*penalty n (z (i+30)) m a

variable {z : ℕ → ℝ} {i j : ℕ}

theorem first {a : ℝ} (p : ∀ l, 0 ≤ z l) (q : Range (observe z))
    (s : Slot.Data z i) (t : Slot.Data z j) (l : Merge.Counts z i j) (d : Paired.Data z i)
    (x : Slot.End z i j) (y : Slot.End z j i) (lo : a ≤ z 2+z 4) :
    priceF z i j a ≤
      (z (i+33)*z (j+29)+z (i+41)*(z (j+39)+z (j+40)))*Slot.F z i j := by
  have u : 0 ≤ z 2+z 4 := add_nonneg (p _) (p _)
  have v : z 2+z 4 ≤ 1 := q.used
  have w : z 1 ≤ 1 := by linarith only [show z 1+z 4 ≤ z 2 from q.longs,v,p 4]
  have cap : 0 ≤ 7/2-3/2*z 1*(1+(z 2+z 4)) := by
    linarith only [mul_le_mul w (add_le_add_right v 1) (add_nonneg zero_le_one u) zero_le_one]
  have nn : 0 ≤ Slot.F z i j := by
    linarith only [(Slot.prices p s t l x.nx y.nx cap).1,p (i+61)]
  have cmp := add_le_add (mul_le_mul_of_nonneg_right l.separated (p (j+29)))
    (mul_le_mul_of_nonneg_right l.blank (add_nonneg (p (j+39)) (p (j+40))))
  refine le_trans ?_ (mul_le_mul_of_nonneg_right cmp nn)
  have m := first_loss u lo (p (i+29)) (p (j+29)) (p (i+30))
    (show 1-(z 2+z 4)-z 3+Merge.loss z i ≤ 1-(z 2+z 4) by linarith only [x.lossR])
  have o := first_loss u lo (p (i+29)) (p (j+29)) (p (i+30)) le_rfl
  have f : Slot.F z i j = 7/2*z (i+29)+z (i+61) -
      ((z (i+29)+z (i+30)/2)*z (j+29)+(z 2+z 4)*z (i+29)*(z (i+29)+z (j+29)/2)) := by
    unfold Slot.F
    rw [← s.mass,← t.mass]
    linarith only [s.partI,d.paid]
  rw [f]
  dsimp only [priceF]
  linarith only [mul_le_mul_of_nonneg_right m (p (j+29)),
    mul_le_mul_of_nonneg_right o (add_nonneg (p (j+39)) (p (j+40)))]

end Four

end
end HP3D.Profile.Compact
