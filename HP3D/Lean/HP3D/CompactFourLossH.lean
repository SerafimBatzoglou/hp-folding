module

public import HP3D.CompactFourLoss

/-! Charge the second loss to the actual safe count before bounding it by the upper endpoint. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Four

def priceH (z : ℕ → ℝ) (i j : ℕ) (b : ℝ) :=
  let s := z (i+30)
  let m := z (j+29)
  z (j+42)*(Paired.Z z i*(3*s+5/4*(z (i+42)-z (i+61))) -
    b*s*(3/2*m+(b+3/40)*(z (i+29)+m/2)))

theorem second {z : ℕ → ℝ} {i j : ℕ} {b : ℝ} (p : ∀ l, 0 ≤ z l)
    (s : Slot.Data z i) (t : Slot.Data z j) (d : Paired.Data z i)
    (gb : z 2 ≤ b) (v : z 4 ≤ 3/40) :
    priceH z i j b ≤ z (i+43)*z (j+42)*Slot.H z i j := by
  have h : z (i+43) ≤ b := by linarith only [gb,d.single,p (i+29),p (i+31)]
  have e := mul_le_mul h (add_le_add gb v) (add_nonneg (p _) (p _)) ((p _).trans h)
  have a := mul_le_mul_of_nonneg_right h (mul_nonneg (p (i+30)) (p (j+29)))
  have c := mul_le_mul_of_nonneg_right e
    (show 0 ≤ z (i+30)*(z (i+29)+z (j+29)/2) by
      have := p (i+30)
      have := p (i+29)
      have := p (j+29)
      positivity)
  dsimp only [priceH,Slot.H]
  rw [d.safe,show z (i+42)-z (i+61) = z (i+60) by linarith only [d.paid],
    ← s.mass,← t.mass,mul_comm (z (i+43)) (z (j+42)),mul_assoc (z (j+42))]
  apply mul_le_mul_of_nonneg_left _ (p _)
  linarith only [a,c]

end Four

end
end HP3D.Profile.Compact
