module

public import HP3D.CompactMergeProducts
public import HP3D.CompactMergePrice

/-! The physical score dominates the full merge cubic before any ordering of the two scans. -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor
open Finset
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

open Local.Batch.Quotient (observe)

theorem scan_lower {z : ℕ → ℝ} (pos : ∀ k, 0 ≤ z k) (r : Range (observe z))
    {i j : ℕ} (a : Counts z i j) (b : Counts z j i)
    (n : z 1 = z (i+29) + z (i+26)) (d : z (i+61) ≤ z (i+29)) {J o : ℝ}
    (u : J ≤ loss z i) (v : J ≤ loss z j) (w : z (j+61)+o ≤ z (j+39)+z (j+40)) :
    per (observe z) (z (i+29)) (z (j+29)) (z (i+61)) (z (j+61)) J o +
      (z 2+z 4)*(z 1-z (i+29)+z (i+61)) +
      1/2*(z 2+z 4-z 3)*(z (i+29)*z (j+29)+z (i+61)*z (j+61)) ≤ scan z i j := by
  have B : z 2+z 4 ≤ 1 := r.used
  have e := matched (add_nonneg (pos 2) (pos 4)) B a.blank (pos (j+64))
    (show J ≤ z (j+27)-(z 2+z 4-z 3) from v) b.step
  have p := mul_le_mul_of_nonneg_left e (mul_nonneg (by norm_num : (0:ℝ) ≤ 9/4)
    (show 0 ≤ z 1-z (i+29) by linarith only [n,pos (i+26)]))
  rw [show z 1-z (i+29) = z (i+26) by linarith only [n]] at p
  have f : 1-(z 2+z 4)-z 3+J ≤ z (i+33) := (add_le_add_right u _).trans a.separated
  have h₁ := add_le_add (mul_le_mul_of_nonneg_right f (pos (j+29)))
    ((mul_le_mul_of_nonneg_left w (sub_nonneg.mpr B)).trans
      (mul_le_mul_of_nonneg_right a.blank (add_nonneg (pos _) (pos _))))
  have h₂ := Cubic.runPrice (pos _) (pos _) (pos _) a.split
  have h₃ := mul_le_mul h₁ h₂ (add_nonneg (mul_nonneg (by norm_num) (pos _)) (pos _))
    (add_nonneg (mul_nonneg (pos _) (pos _)) (mul_nonneg (pos _) (add_nonneg (pos _) (pos _))))
  have h₄ := mul_le_mul (mul_le_mul_of_nonneg_left a.right (by norm_num : (0:ℝ) ≤ 1/2))
    (add_le_add (le_refl (z (i+29)*z (j+29))) (mul_le_mul a.tail b.tail (pos _) (pos _)))
    (add_nonneg (mul_nonneg (pos _) (pos _)) (mul_nonneg (pos _) (pos _)))
    (mul_nonneg (by norm_num) (pos _))
  have h₅ := ending_lower pos a b d
  have h₆ := singles_lower pos r a b d
  simp only [scan,per,balance,observe]
  rw [show z 1-z (i+29) = z (i+26) by linarith only [n]]
  linarith only [p,h₃,h₄,h₅,h₆]

def J (n m u w v : ℝ) := max |n-m| (u+w-v)
def surplus (u w v : ℝ) := max 0 (v-u-w)

theorem J_swap (n m u w v : ℝ) : J n m u w v = J m n w u v := by
  unfold J
  rw [abs_sub_comm,add_comm u]

theorem surplus_swap (u w v : ℝ) : surplus u w v = surplus w u v := by
  unfold surplus
  rw [sub_right_comm]

theorem lower {p : ArcId → ℝ} (h : Flow p) (cap : 500*col p 1 ≤ 73) :
    gap (observe (col p)) (col p 29) (col p 315) (col p 61) (col p 347)
      (J (col p 29) (col p 315) (col p 61) (col p 347) (col p 4))
      (surplus (col p 61) (col p 347) (col p 4)) ≤ score (col p)-(observe (col p)).target := by
  let z := col p
  have pos : ∀ i, 0 ≤ z i := fun i => (h.unit i).1
  have a := forward h
  have b := reverse h
  have l : J (z 29) (z 315) (z 61) (z 347) (z 4) ≤ loss z 0 :=
    max_le a.difference a.combined
  have r : J (z 29) (z 315) (z 61) (z 347) (z 4) ≤ loss z 286 := by
    rw [J_swap]
    exact max_le b.difference b.combined
  have t : 0 ≤ z 2+z 4-z 3 := by
    have m : z 1+z 3 ≤ z 2 := h.range.blocks
    linarith only [m,pos 1,pos 4]
  have o : z 347 + surplus (z 61) (z 347) (z 4) ≤ z 325+z 326 := by
    rw [surplus_swap]
    exact b.cover (pos _)
  have o' : z 61 + surplus (z 61) (z 347) (z 4) ≤ z 39+z 40 := a.cover (pos _)
  obtain ⟨n,m,_⟩ := Run.identities h
  obtain ⟨d,e,_⟩ := Run.recovered h
  have A := scan_lower pos h.range a b n (sub_nonneg.mp d) l r o
  have B := scan_lower pos h.range b a m (sub_nonneg.mp e) r l o'
  have C := tangent t a.right b.right (pos 29) (pos 315)
  have D := kept h cap
  unfold Run.discount squares at D
  unfold gap Stats.base
  norm_num [z,observe] at A B C ⊢
  linarith only [A,B,C,D]

end
end HP3D.Profile.Compact.Merge
