module

public import HP3D.CompactJointGroups

/-! The joint lower price for the principal slot products, including both residual corrections. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Joint

structure Terms where
  P : ℕ → ℝ
  t : ℝ
  u : ℝ
  L : ℝ
  H : ℝ
  low : ℝ
  high : ℝ

open Paired (payment items)
open Local.Batch.Quotient (observe)
variable {z : ℕ → ℝ} {i j : ℕ} {a b : ℝ}

def Terms.change (T : Terms) (z : ℕ → ℝ) (j : ℕ) (k : ℕ) : ℝ :=
  if k < 3 then T.low*(z (j+122)-Clear.second z j 2)
  else T.high*(z (j+123)-Clear.second z j 1)

structure Valid (T : Terms) (z : ℕ → ℝ) (i j : ℕ) (a b : ℝ) : Prop where
  source_le : ∀ k < 9, T.P k ≤ source z i a b k
  low : 0 ≤ T.low
  high : 0 ≤ T.high
  plane : ∀ k < 10, T.L + T.low*(z (j+122)-Clear.second z j 2) ≤
    chord k T.t (Clear.first z i 2) (z (j+122))
  plane' : ∀ k < 10, T.H + T.high*(z (j+123)-Clear.second z j 1) ≤
    chord k T.u (Clear.first z i 1) (z (j+123))

def bound (z : ℕ → ℝ) (i j : ℕ) (a b : ℝ) (T : Terms) : ℝ :=
  nine z j fun k => (if k < 3 then T.L else T.H)*source z i a b k + T.P k*T.change z j k

theorem price {T : Terms} (V : Valid T z i j a b)
    (p : ∀ k, 0 ≤ z k) (e : z (i+175) ≤ 1) (s : Range (observe z))
    (c : Clear.Data z i) (d : Clear.Data z j) (u : Paired.Data z i)
    (v : Paired.Data z j) (f : Slot.Data z j) (r : Slot.End z i j)
    (h : Merge.Counts z j i) (an : 0 ≤ a) (bn : 0 ≤ b)
    (ag : a ≤ z 2) (bb : b ≤ 1-(z 2+z 4)) :
    bound z i j a b T ≤ Credits.sum z (items.map (Paired.Item.row i j))/8 := by
  have m : a ≤ z (j+25) := by linarith only [ag,f.mass,p 4]
  apply le_trans _ (Paired.payment_lower items p an bn m (bb.trans h.blank) le_rfl le_rfl)
  rw [grouped v]
  obtain ⟨lA,hA,lB,hB⟩ := differences p e s c d u v f r
  have A := product (Clear.clear c).1 (p _) lA hA V.plane
  have B := product (Clear.clear c).2.1.le (p _) lB hB V.plane'
  apply nine_le p
  intro k hk
  have F := source_nonneg p an bn i k
  have G := V.source_le k hk
  unfold Terms.change
  by_cases kl : k < 3
  · simp only [ite_eq_left kl]
    have t := corrected zero_le_one F G V.low (Clear.clear d).2.2.1 A
    rw [one_mul,one_mul] at t
    linarith only [t]
  simp only [ite_eq_right kl]
  have t := corrected zero_le_one F G V.high (Clear.clear d).2.2.2.1 B
  rw [one_mul,one_mul] at t
  linarith only [t]

end Joint

end
end HP3D.Profile.Compact
