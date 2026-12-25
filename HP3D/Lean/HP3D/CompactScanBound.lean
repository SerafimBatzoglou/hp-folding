module

public import HP3D.CompactTwentyFour

/-! Lower the twenty-four terms to a cubic in the two sets of run statistics. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Cubic
open Local.Batch.Quotient (observe)

def side (μ R x n m u w : ℝ) :=
  9/4*(x-n)*(μ-R+(1-μ)*w) + 1/2*(μ-R)*(n*m+u*w) +
  ((1-μ-R)*m+(1-μ)*w)*(153/50*n+u)

def gain (μ R x n m u w : ℝ) :=
  μ*(n-u+(m-w)) + side μ R x n m u w + side μ R x m n w u

theorem runPrice {n a b u : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (s : n ≤ a+b+u) :
    153/50*n+u ≤ (7540*n+4708*a+5000*b+9000*u)/4000 := by
  linarith only [hn,hb,hu,s]

theorem matched {μ t a q y w : ℝ} (p : 0 ≤ μ)
    (b : μ ≤ 1) (c : 1-μ ≤ a) (r : 0 ≤ y) (s : t ≤ q)
    (d : w ≤ y + q - t) :
    t+(1-μ)*w ≤ q+a*y := by
  have i := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr b)
  have j := mul_le_mul_of_nonneg_right c r
  have k := mul_nonneg p (sub_nonneg.mpr s)
  linarith only [i,j,k]

theorem scan_lower {z : ℕ → ℝ} (pos : ∀ k, 0 ≤ z k) (r : Range (observe z))
    {i j : ℕ} (a : SlotsAt z i) (b : SlotsAt z j)
    (n : z 1 = z (i+29) + z (i+26)) :
    side (z 2+z 4) (z 3) (z 1) (z (i+29)) (z (j+29)) (z (i+61)) (z (j+61)) ≤
      scan z i j := by
  have B : z 2+z 4 ≤ 1 := r.used
  have t : 0 ≤ z 2+z 4-z 3 := by
    have h : z 1+z 3 ≤ z 2 := r.blocks
    linarith only [h,pos 1,pos 4]
  have u := matched (add_nonneg (pos 2) (pos 4)) B a.blank (pos _) b.pairs b.step
  have s := mul_le_mul a.tail b.tail (pos _) (pos _)
  have d := add_le_add (mul_le_mul_of_nonneg_right a.clear (pos (j+29)))
    (mul_le_mul a.blank b.follow (pos _) (pos _))
  have c := runPrice (pos _) (pos _) (pos _) a.split
  unfold side scan
  rw [show z 1-z (i+29) = z (i+26) by linarith only [n]]
  apply add_le_add
  · refine add_le_add (mul_le_mul_of_nonneg_left u (mul_nonneg (by norm_num) (pos _))) ?_
    exact mul_le_mul (mul_le_mul_of_nonneg_left a.right (by norm_num))
      (add_le_add le_rfl s) (add_nonneg (mul_nonneg (pos _) (pos _)) (mul_nonneg (pos _) (pos _)))
      (mul_nonneg (by norm_num) (pos _))
  exact mul_le_mul d c (add_nonneg (mul_nonneg (by norm_num) (pos _)) (pos _))
    (add_nonneg (mul_nonneg (pos _) (pos _)) (mul_nonneg (pos _) (pos _)))

theorem short {p : ArcId → ℝ} (h : Flow p) (cap : 500*col p 1 ≤ 73)
    (q : score (col p) < (observe (col p)).target) :
    (observe (col p)).base +
      gain (col p 2+col p 4) (col p 3) (col p 1) (col p 29) (col p 315)
        (col p 61) (col p 347) < 9*col p 1*(col p 2+col p 4) := by
  obtain ⟨a,b⟩ := slots h
  obtain ⟨l,r,_⟩ := Run.identities h
  have A := scan_lower (fun i => (h.unit i).1) h.range a b l
  have B := scan_lower (fun i => (h.unit i).1) h.range b a r
  have T := kept h cap
  unfold Run.discount at T
  change 7/2 + col p 2 - (observe (col p)).target + _ < _
  unfold gain
  norm_num at A B
  linarith only [A,B,T,q]

end Cubic

end
end HP3D.Profile.Compact
