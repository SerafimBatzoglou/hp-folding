module

public import HP3D.CompactSixData
public import HP3D.CompactSixScalar

/-! Recover the pure H and K payments and the free windows without assuming positive tangents. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

open Local.Batch.Quotient (observe)
open Paired (Z tail)
variable {z : ℕ → ℝ} {i j u w : ℕ} {b : ℝ}

def pureH (z : ℕ → ℝ) (i j : ℕ) (t : ℝ) :=
  1/2*z (j+29)*(z (j+31)*H t (z (i+26)) (z (i+29))+
    z (i+31)*H t (z (j+26)) (z (j+29)))

theorem on_H (t : ℝ) (p : ∀ k, 0 ≤ z k) (d : Paired.Data z i) (e : Paired.Data z j)
    (a : Data z i u) (l : z 1 = z (i+29)+z (i+26)) (r : z 1 = z (j+29)+z (j+26))
    (v : z 1+z 4 ≤ 271/1000) : pureH z i j t ≤ pair z i j := by
  have aux (k : ℕ) (g : z 1 = z (k+29)+z (k+26)) :
      H t (z (k+26)) (z (k+29)) ≤ z (k+26)*z (i+43) := by
    apply le_trans (H_le t (p _) (by linarith only [g,v,p 4,p (k+26)]))
    exact mul_le_mul_of_nonneg_left (by linarith only [g,a.spare]) (p _)
  have h := add_le_add (mul_le_mul_of_nonneg_left (aux i l) (p (j+31)))
    (mul_le_mul_of_nonneg_left (aux j r) (p (i+31)))
  unfold pureH pair
  rw [d.mirror,e.mirror]
  linarith only [mul_le_mul_of_nonneg_left h (p (j+29))]

def pureK (z : ℕ → ℝ) (i j : ℕ) (s t b : ℝ) :=
  3/8*tail z i*(z (j+31)*T s (z (i+26)) +
    z (i+29)*K t (min b (1/2)) (Z z j) (z (j+29)+z 4) (Clear.group z j))

theorem on_K (s t : ℝ) (p : ∀ k, 0 ≤ z k) (r : Range (observe z))
    (d : Paired.Data z i) (e : Paired.Data z j) (a : Data z j w)
    (y : Slot.End z j i) (l : z 1 = z (i+29)+z (i+26))
    (v : z 1+z 4 ≤ 271/1000) (bg : z 2 ≤ b) : pureK z i j s t b ≤ late z i j := by
  have A := T_le s (p (i+26)) (show z (i+26) ≤ z (j+57) by linarith only [a.tall,p (i+29),l])
  have R : z 1+z 3 ≤ z 2 := r.blocks
  have S : z 2+z 3 ≤ 1 := r.starts
  have m : Clear.group z j ≤ min b (1/2) := by
    unfold Clear.group
    exact le_min (by linarith only [y.loss0,bg,R,p 1]) (by linarith only [y.loss0,R,S,p 1])
  have h : Z z j+(z (j+29)+z 4)-Clear.group z j ≤ z (j+57) := by
    unfold Z Clear.group Merge.loss
    linarith only [a.blank]
  have q : 0 ≤ Z z j := by rw [e.safe]; exact p _
  have B := K_le t q (add_nonneg (p _) (p _)) (by linarith only [v,y.nx])
    (sub_nonneg.mpr y.lossR) m h
  rw [e.safe] at B
  have c := add_le_add (mul_le_mul_of_nonneg_left A (p (j+31)))
    (mul_le_mul_of_nonneg_left B (p (i+29)))
  unfold pureK late
  rw [d.tail,d.mirror,e.safe]
  unfold Clear.group
  linarith only [mul_le_mul_of_nonneg_left c (p (i+51))]

def windows (z : ℕ → ℝ) (i j : ℕ) :=
  5/4*(z (i+29)-z (i+42))*(1-z 2-z 4-3*Clear.group z i)*z (j+88)

theorem on_windows (p : ∀ k, 0 ≤ z k) (d : Data z i u) (j : ℕ) :
    windows z i j ≤ free z i j := by
  have h : 1-z 2-z 4-3*Clear.group z i ≤ z (i+89) := by
    unfold Clear.group Merge.loss
    linarith only [d.openings]
  unfold windows free
  rw [show z (i+29)-z (i+42) = z (i+87) by linarith only [d.single]]
  linarith only [mul_le_mul_of_nonneg_left h (mul_nonneg (p (i+87)) (p (j+88)))]

end Six

end
end HP3D.Profile.Compact
