module

public import HP3D.CompactSixRecovery

/-! The length-two price and the combined loss bound for all three shift lengths. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

variable {z : ℕ → ℝ} {i j u w : ℕ} {ρ : ℝ}

def rate (z : ℕ → ℝ) (i j : ℕ) (ρ : ℝ) := W ρ (z 1) (z (i+29)) (z (j+29))

def earned (z : ℕ → ℝ) (u w k : ℕ) :=
  z (u+k)*z (w+k+2)+z (u+k+1)*z (w+k+3)

theorem rate_pos (p : ∀ k, 0 ≤ z k) (x : Slot.End z i j) (y : Slot.End z j i)
    (v : z 1+z 4 ≤ 271/1000) (r : 0 ≤ ρ) (s : ρ ≤ 1/4) :
    0 ≤ rate z i j ρ :=
  (W_pos r s (p _) (by linarith only [v,p 4]) x.nx y.nx).le

theorem payment (ρ : ℝ) (p : ∀ k, 0 ≤ z k) (l : Data z i u) (r : Data z j w)
    (k : ℕ) (a : 1 = z (w+k+4)+z 1) (b : 1 ≤ z (w+k+5)+z 1+z 1+z (j+29)) :
    rate z i j ρ * earned z u w k ≤ shift z u w k := by
  have h := W_le ρ (p 1) (p (i+29))
    (show 1 ≤ z (w+k+5) + 2*z 1 + z (j+29) by linarith only [b])
  unfold rate earned shift
  rw [mul_comm (W _ _ _ _),show z (w+k+4) = 1-z 1 by linarith only [a],
    show z (u+597) = 1-z 1-z (i+29) by linarith only [l.offset],
    show z (w+596) = 1-z 1 by linarith only [r.source]]
  exact mul_le_mul_of_nonneg_left h (add_nonneg (mul_nonneg (p _) (p _))
    (mul_nonneg (p _) (p _)))

def short (z : ℕ → ℝ) (i j w : ℕ) (ρ : ℝ) :=
  rate z i j ρ*((z (i+42)-z (i+61)-z (i+71))*z (w+600)+z (i+71)*z (w+601))

theorem short_lower (p : ∀ k, 0 ≤ z k) (l : Data z i u) (r : Data z j w)
    (q : 0 ≤ rate z i j ρ) : short z i j w ρ ≤ shift z u w 598 := by
  apply le_trans _ (payment ρ p l r 598 r.unit2 r.floor2)
  apply mul_le_mul_of_nonneg_left _ q
  have h : z (i+42)-z (i+61)-z (i+71) ≤ z (u+598) := by
    linarith only [l.loss,l.part3,l.part4]
  change _ ≤ z (u+598)*z (w+600)+z (u+599)*z (w+601)
  rw [l.next2]
  exact add_le_add (mul_le_mul_of_nonneg_right (by rwa [l.next2] at h) (p _)) le_rfl

def shifted (z : ℕ → ℝ) (i j w : ℕ) (ρ : ℝ) :=
  rate z i j ρ*(
    (z (i+52)-z (i+71))*z (w+600) + z (i+71)*z (w+601) +
    (z (i+71)-z (i+187))*z (w+606) + z (i+187)*z (w+607) +
    (z (i+187)-z (i+199))*z (w+612) + z (i+199)*z (w+613) -
    (z (i+61)+z (i+52)-z (i+42))*z (w+600))

theorem all_lower (p : ∀ k, 0 ≤ z k) (l : Data z i u) (r : Data z j w)
    (q : 0 ≤ rate z i j ρ) :
    shifted z i j w ρ ≤ shift z u w 598 + shift z u w 604 + shift z u w 610 := by
  apply le_trans _ (add_le_add (add_le_add (payment ρ p l r 598 r.unit2 r.floor2)
    (payment ρ p l r 604 r.unit3 r.floor3)) (payment ρ p l r 610 r.unit4 r.floor4))
  rw [← mul_add,← mul_add]
  apply mul_le_mul_of_nonneg_left _ q
  have a : 0 ≤ z (i+71)-z (i+187)-z (u+604) := by linarith only [l.part3]
  have b : 0 ≤ z (i+187)-z (i+199)-z (u+610) := by linarith only [l.part4]
  have e := losses a b r.nested3 r.nested4 (p (w+600))
    (show z (i+52)-z (i+71)-z (u+598)+(z (i+71)-z (i+187)-z (u+604))+
      (z (i+187)-z (i+199)-z (u+610)) ≤ z (i+61)+z (i+52)-z (i+42) by
      linarith only [l.loss])
  unfold earned
  simp only [Nat.add_assoc,Nat.reduceAdd,← l.next2,← l.next3,← l.next4]
  linarith only [e]

end Six

end
end HP3D.Profile.Compact
