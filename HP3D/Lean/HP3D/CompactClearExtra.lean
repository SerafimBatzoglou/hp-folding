module

public import HP3D.CompactClearRows

/-! Two constant lower bounds and a tangent for the eight extra payments per scan. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Local.Batch.Quotient (observe)

variable {z : ℕ → ℝ} {i j : ℕ} {b θ : ℝ}

def K (b t : ℝ) := max 0 (1-t*b-1/10)*max 0 (1-(t+1)*b)

theorem constant {a c t : ℝ} (p : 0 ≤ a) (q : 0 ≤ c)
    (l : 1-t*b-1/10 ≤ a) (r : 1-(t+1)*b ≤ c) :
    K b t ≤ a*c :=
  mul_le_mul (max_le p l) (max_le q r) (le_max_left _ _) p

theorem eight_lower (p : ∀ k, 0 ≤ z k) {L H T : ℝ}
    (l : L ≤ z (i+120)*z (j+122)) (h : H ≤ z (i+121)*z (j+123))
    (t : T ≤ z (i+121)*z (j+123)) :
    eight z i j L H T ≤ actual z i j := by
  have n : 0 ≤ lowWeight z i j := by
    unfold lowWeight
    have := p (i+29)
    have := p (j+174)
    have := p (j+126)
    have := p (j+128)
    have := p (i+170)
    have := p (j+176)
    have := p (i+171)
    have := p (j+175)
    positivity
  have m : 0 ≤ highWeight z i j := by
    unfold highWeight
    have := p (i+29)
    have := p (j+174)
    have := p (j+125)
    have := p (j+127)
    have := p (j+129)
    have := p (i+170)
    have := p (j+176)
    have := p (i+171)
    have := p (j+177)
    positivity
  exact add_le_add (add_le_add (mul_le_mul_of_nonneg_right l n)
    (mul_le_mul_of_nonneg_right h m))
    (mul_le_mul_of_nonneg_right t (mul_nonneg (mul_nonneg (by norm_num) (p _)) (p _)))

def small (z : ℕ → ℝ) (i j : ℕ) (b θ : ℝ) :=
  eight z i j (K b 2) (K b 1) (Four.high z i (θ+3/50))

theorem small_lower (p : ∀ k, 0 ≤ z k) (q : Range (observe z))
    (d : Four.Data z i) (e : Paired.Data z j) (t : Slot.Data z j)
    (a : Slot.End z i j) (c : Data z i)
    (bg : z 2 ≤ b) (v : z 4 ≤ 1/20) (k : 0 ≤ θ) :
    small z i j b θ ≤ actual z i j := by
  have rg : z 1+z 3 ≤ z 2 := q.blocks
  have w : z 3 ≤ 1/2 := by linarith only [show z 2+z 3 ≤ 1 from q.starts,rg,p 1]
  have s : z 4 ≤ 2*z 3 := q.supply
  have o : z 4 ≤ z (i+27) := by linarith only [c.group,c.space,p 1,p (i+29)]
  apply eight_lower p
  · apply constant (p _) (p _)
    · linarith only [d.low,o,v,bg,p (i+61)]
    linarith only [t.emptyB,rg,p 1,bg]
  · apply constant (p _) (p _)
    · linarith only [d.high,v,bg,p (i+61)]
    linarith only [e.otherB,rg,p 1,bg]
  apply Four.line (p _) (p _) _ _ _ _ (p _) (by linarith only [v])
    (p _) w (by linarith only [k])
  · linarith only [d.high]
  · linarith only [e.otherB]
  · linarith only [s,p (i+61)]
  linarith only [a.uv,p 4]

end Clear

end
end HP3D.Profile.Compact
