module

public import HP3D.CompactSlotTangent

/-! Combine the three slot partitions to give the extra payment in SLOT_CUBIC (2). -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

theorem bound {z : ℕ → ℝ} {i j : ℕ} (p : ∀ l, 0 ≤ z l)
    (d : Data z i) (e : Data z j) (v : z 4 ≤ 1/8)
    (a : z 1 = z (i+29)+z (i+26)) (b : z 1 = z (j+29)+z (j+26))
    {α : ℝ} (h : 0 ≤ α) (k : α ≤ z 2+z 4) (one : z 2+z 4 ≤ 1) :
    W α (z 2) (z 3) (z 4) (z 1) (z (i+29)) (z (j+29)) (z (j+61)) ≤ paid z i j := by
  have m := k.trans_eq e.mass
  have l : 0 ≤ z 4+z (i+26) := add_nonneg (p _) (p _)
  have f : tangent (z 2) (z 3) (z 4) *
      ((z 4+z (i+26)+α*z (i+29))*z (j+26)) ≤ first z i j := by
    apply common p d e v (add_nonneg l (mul_nonneg h (p _))) _ _ e.partP
    · linarith only [a,d.longs,mul_le_of_le_one_left (p (i+29)) (k.trans one)]
    linarith only [d.budget,mul_le_mul m d.run (p _) (p _)]
  have s : tangent (z 2) (z 3) (z 4) *
      ((z 4+z (i+26)+2*α*z (i+29))*z (j+61)) ≤ second z i j := by
    have c := add_nonneg l (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) h) (p (i+29)))
    apply common p d e v c _ _ e.partU
    · linarith only [d.nextA,mul_le_mul m d.spanA (add_nonneg (p _) (p _)) (p _)]
    linarith only [d.nextB,mul_le_mul m d.spanB (add_nonneg (p _) (p _)) (p _)]
  have t : tangent (z 2) (z 3) (z 4) *
      ((z 4+α*z (i+26))*(z (j+29)-z (j+61))) ≤ third z i j := by
    have z' : z (j+29)-z (j+61) = z (j+128)+z (j+129) := by linarith only [e.partD]
    apply common p d e v (add_nonneg (p _) (mul_nonneg h (p _))) _ _ z'
    · exact add_le_add d.matchA (mul_le_mul m d.endA (p _) (p _))
    exact add_le_add d.matchB (mul_le_mul m d.endB (p _) (p _))
  unfold W paid
  rw [show z 1-z (i+29) = z (i+26) by linarith only [a],
    show z 1-z (j+29) = z (j+26) by linarith only [b]]
  linarith only [f,s,t]

end Slot

end
end HP3D.Profile.Compact
