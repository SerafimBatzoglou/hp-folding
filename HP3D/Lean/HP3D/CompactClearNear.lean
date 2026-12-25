module

public import HP3D.CompactClearParts

/-! The overlap price for the 116 main products, including both correction terms. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Clear

open Paired (payment items payment_lower)
variable {z : ℕ → ℝ} {i j : ℕ} {l b x : ℝ}

theorem discounted (p : ∀ k, 0 ≤ z k) (c : Slot.Data z i) (e : Data z j)
    (d : Paired.Data z j) (a : 0 ≤ l) (u : l ≤ 1) (v : 0 ≤ b) :
    rebate z i j l ≤ payment z i j l b ((1-l)*(z (j+122)-second z j 2))
      ((1-l)*(z (j+123)-second z j 1)) items := by
  have h := sub_nonneg.mpr u
  obtain ⟨_,_,s,t,w,y⟩ := clear e
  have r := sub_nonneg.mpr s
  have q := sub_nonneg.mpr t
  refine le_trans ?_ (subset take items p a v (mul_nonneg h r) (mul_nonneg h q))
  rw [selected,d.first,d.second]
  unfold rebate
  rw [mul_assoc (3/4:ℝ),mul_add (1-l)]
  exact mul_le_mul_of_nonneg_left
    (add_le_add (claim (p _) (add_nonneg (p _) (p _)) c.longs w r h)
      (claim (p _) (add_nonneg (p _) (p _)) (by linarith only [c.budget]) y q h)) (by norm_num)

def near (z : ℕ → ℝ) (i j : ℕ) (l b x : ℝ) :=
  payment z i j l b (plane z i j l x 2) (plane z i j l x 1) items + rebate z i j l

theorem price (p : ∀ k, 0 ≤ z k) (c : Slot.Data z i) (f : Slot.Data z j)
    (d : Data z i) (e : Data z j) (g : Paired.Data z j) (r : Merge.Counts z j i)
    (a : 0 ≤ l) (lo : l ≤ z 2) (xx : x ≤ z 1)
    (v : 0 ≤ b) (bv : b ≤ 1-(z 2+z 4)) :
    near z i j l b x ≤ Credits.sum z (items.map (Paired.Item.row i j))/8 := by
  obtain ⟨m,n⟩ := both p d e lo xx
  have u : l ≤ 1 := by linarith only [lo,bv,v,p 4]
  have t : l ≤ z (j+25) := by linarith only [lo,f.mass,p 4]
  have s := payment_lower items p a v t (bv.trans r.blank) m n
  rw [linear] at s
  exact le_trans (add_le_add le_rfl (discounted p c e g a u v)) s

end Clear

end
end HP3D.Profile.Compact
