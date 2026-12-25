module

public import HP3D.CompactClearExtra

/-! Clearance bounds with a lower endpoint for the unmatched rate. Zero is allowed. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

def group (z : ℕ → ℝ) (i : ℕ) := z 3-Merge.loss z i
def first (z : ℕ → ℝ) (i : ℕ) (t : ℝ) :=
  1-z 2-z 4-t*group z i+z (i+31)
def second (z : ℕ → ℝ) (j : ℕ) (t : ℝ) :=
  1-z 1-(t+1)*(z (j+29)+z 4-z (j+61))-z (j+42)

def short (z : ℕ → ℝ) (i : ℕ) := z 4-z (i+39)-z (i+40)
def overlap (z : ℕ → ℝ) (i : ℕ) :=
  2*z (i+29)-z (i+61)-z (i+63)+z 1+z 4-z (i+27)
def credit (z : ℕ → ℝ) (i : ℕ) (t : ℝ) := (t+1)*short z i + t*overlap z i

variable {z : ℕ → ℝ} {i j : ℕ} {l x : ℝ}

theorem recorded (d : Data z i) : group z i = z (i+174) := by
  unfold group Merge.loss
  linarith only [d.group]

theorem clear (d : Data z i) :
    first z i 2 ≤ z (i+120) ∧ first z i 1 = z (i+121) ∧
    second z i 2 ≤ z (i+122) ∧ second z i 1 ≤ z (i+123) ∧
    credit z i 2 ≤ z (i+122)-second z i 2 ∧
    credit z i 1 ≤ z (i+123)-second z i 1 := by
  unfold first second credit short overlap
  rw [recorded d]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · linarith only [d.pair]
  · linarith only [d.equal]
  · linarith only [d.basicA,d.available]
  · linarith only [d.basicB,d.available]
  · linarith only [d.correctA]
  linarith only [d.correctB]

def plane (z : ℕ → ℝ) (i j : ℕ) (l x t : ℝ) :=
  (1-l)*second z j t + (1-x)*(first z i t-(1-l))

theorem plane_le {U V a b c d : ℝ} (b0 : 0 ≤ b)
    (ac : c ≤ a) (au : a ≤ U) (bv : b ≤ V) :
    U*d + V*(c-U) + U*(b-d) ≤ a*b := by
  have q := mul_nonneg (sub_nonneg.mpr au) (sub_nonneg.mpr bv)
  have k := mul_le_mul_of_nonneg_right ac (b0.trans bv)
  linarith only [q,k]

theorem both (p : ∀ k, 0 ≤ z k) (d : Data z i) (e : Data z j)
    (lo : l ≤ z 2) (xx : x ≤ z 1) :
    plane z i j l x 2 + (1-l)*(z (j+122)-second z j 2) ≤ z (i+120)*z (j+122) ∧
    plane z i j l x 1 + (1-l)*(z (j+123)-second z j 1) ≤ z (i+121)*z (j+123) := by
  unfold plane
  constructor
  · exact plane_le (p _) (clear d).1 (by linarith only [d.capA,lo,p 4])
      (by linarith only [e.rightA,xx,p 4])
  exact plane_le (p _) (clear d).2.1.le (by linarith only [d.capB,lo,p 4])
    (by linarith only [e.rightB,xx,p 4])

end Clear

end
end HP3D.Profile.Compact
