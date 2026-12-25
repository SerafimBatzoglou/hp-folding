module

public import HP3D.CompactMiddleFrame

/-! Joint clearance by a tangent, ten chords and a nonnegative correction. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Joint

open Local.Batch.Quotient (observe)

def center (k : ℕ) : ℝ := (6*(k:ℝ)-37)/40
def chord (k : ℕ) (t a b : ℝ) : ℝ :=
  ((t-center k)*a + (t+center k)*b)/2 - (t^2-(center k)^2+9/1600)/4

theorem intervals {x : ℝ} (l : -1 ≤ x) (u : x ≤ 1/2) :
    ∃ k : ℕ, k < 10 ∧ center k-3/40 ≤ x ∧ x ≤ center k+3/40 := by
  unfold center
  rcases le_total x (-17/20) with t|t
  · exact ⟨0,by decide,by norm_num; linarith only [l],by norm_num; linarith only [t]⟩
  have a1 := t
  rcases le_total x (-14/20) with t|t
  · exact ⟨1,by decide,by norm_num; linarith only [a1],by norm_num; linarith only [t]⟩
  have a2 := t
  rcases le_total x (-11/20) with t|t
  · exact ⟨2,by decide,by norm_num; linarith only [a2],by norm_num; linarith only [t]⟩
  have a3 := t
  rcases le_total x (-8/20) with t|t
  · exact ⟨3,by decide,by norm_num; linarith only [a3],by norm_num; linarith only [t]⟩
  have a4 := t
  rcases le_total x (-5/20) with t|t
  · exact ⟨4,by decide,by norm_num; linarith only [a4],by norm_num; linarith only [t]⟩
  have a5 := t
  rcases le_total x (-2/20) with t|t
  · exact ⟨5,by decide,by norm_num; linarith only [a5],by norm_num; linarith only [t]⟩
  have a6 := t
  rcases le_total x (1/20) with t|t
  · exact ⟨6,by decide,by norm_num; linarith only [a6],by norm_num; linarith only [t]⟩
  have a7 := t
  rcases le_total x (4/20) with t|t
  · exact ⟨7,by decide,by norm_num; linarith only [a7],by norm_num; linarith only [t]⟩
  have a8 := t
  rcases le_total x (7/20) with t|t
  · exact ⟨8,by decide,by norm_num; linarith only [a8],by norm_num; linarith only [t]⟩
  have a9 := t
  exact ⟨9,by decide,by norm_num; linarith only [a9],by norm_num; linarith only [u]⟩

theorem product {t a b A L : ℝ} (d : a ≤ A) (b0 : 0 ≤ b)
    (lo : -1 ≤ a-b) (hi : a-b ≤ 1/2) (e : ∀ k < 10, L ≤ chord k t a b) :
    L ≤ A*b := by
  obtain ⟨k,r,l,u⟩ := intervals lo hi
  apply le_trans (e k r)
  apply le_trans _ (mul_le_mul_of_nonneg_right d b0)
  have s := mul_nonneg (sub_nonneg.mpr l) (sub_nonneg.mpr u)
  unfold chord
  linarith only [s,sq_nonneg (a+b-t)]

theorem differences {z : ℕ → ℝ} {i j : ℕ} (p : ∀ k, 0 ≤ z k) (e : z (i+175) ≤ 1)
    (s : Range (observe z)) (c : Clear.Data z i) (d : Clear.Data z j)
    (a : Paired.Data z i) (b : Paired.Data z j) (f : Slot.Data z j) (r : Slot.End z i j) :
    -1 ≤ Clear.first z i 2-z (j+122) ∧ Clear.first z i 2-z (j+122) ≤ 1/2 ∧
    -1 ≤ Clear.first z i 1-z (j+123) ∧ Clear.first z i 1-z (j+123) ≤ 1/2 := by
  have h : z 3 ≤ 1/2 := by
    have u : z 1+z 3 ≤ z 2 := s.blocks
    have t : z 2+z 3 ≤ 1 := s.starts
    linarith only [u,t,p 1]
  have m : z (i+174) ≤ 1-z 2-z 4 := by linarith only [c.broad,e]
  have n : z (i+174)-z 4 ≤ z (i+31) := by linarith only [a.free,c.group,p (i+61)]
  have k : z (i+31) ≤ z (i+174) := by linarith only [a.starts,c.group]
  have w : z 3-z 4 ≤ z (i+174) := by
    rw [← Clear.recorded c]
    unfold Clear.group
    linarith only [r.lossV]
  unfold Clear.first
  rw [Clear.recorded c]
  refine ⟨?_,?_,?_,?_⟩
  · linarith only [m,n,d.rightA,p 1]
  · linarith only [w,k,f.emptyB,h]
  · linarith only [m,n,d.rightB,p 1,p (i+174)]
  linarith only [k,b.otherB,h,p 4]

theorem corrected {Q F P D b L slope A : ℝ} (q : 0 ≤ Q) (f : 0 ≤ F)
    (g : P ≤ F) (l : 0 ≤ slope) (s : D ≤ b) (u : L+slope*(b-D) ≤ A*b) :
    Q*(L*F+slope*P*(b-D)) ≤ Q*F*(A*b) := by
  rw [mul_assoc Q]
  apply mul_le_mul_of_nonneg_left _ q
  have t := mul_le_mul_of_nonneg_left u f
  have v := mul_nonneg (mul_nonneg l (sub_nonneg.mpr g)) (sub_nonneg.mpr s)
  linarith only [t,v]

end Joint

end
end HP3D.Profile.Compact
