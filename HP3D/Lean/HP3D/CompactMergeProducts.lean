module

public import HP3D.CompactMergeRows

/-! Local lower bounds on mergers, retained singles, run endings and three square terms. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Merge
open Local.Batch.Quotient (observe)

variable {z : ℕ → ℝ} {i j : ℕ}

theorem Counts.difference (a : Counts z i j) :
    |z (i+29)-z (j+29)| ≤ loss z i := by
  exact abs_le.mpr ⟨by linarith only [a.reverse],a.forward⟩

theorem Counts.cover (a : Counts z i j) (p : 0 ≤ z (i+40)) :
    z (i+61)+max 0 (z 4-z (i+61)-z (j+61)) ≤ z (i+39)+z (i+40) := by
  rw [add_max]
  apply max_le <;> linarith only [p,a.matched,a.follow]

theorem matched {μ t a q y w J : ℝ} (p : 0 ≤ μ)
    (b : μ ≤ 1) (c : 1-μ ≤ a) (r : 0 ≤ y) (s : J ≤ q-t)
    (d : w ≤ y + q - t) :
    t+μ*J+(1-μ)*w ≤ q+a*y := by
  have l := mul_le_mul_of_nonneg_left d (sub_nonneg.mpr b)
  have m := mul_le_mul_of_nonneg_right c r
  have n := mul_le_mul_of_nonneg_left s p
  linarith only [l,m,n]

theorem singles_lower (pos : ∀ k, 0 ≤ z k) (r : Range (observe z))
    (a : Counts z i j) (b : Counts z j i) (d : z (i+61) ≤ z (i+29)) :
    z (j+61)*((1-z 1)*(z 2-z 1-z 4)-(z 2+z 4)*(z (i+29)-z (i+61))) ≤ singles z i j := by
  have h : z 2+z 4 ≤ 1 := r.used
  have x : 0 ≤ 1-z 1 := by
    have l : z 1+z 4 ≤ z 2 := r.longs
    linarith only [l,h,pos 4]
  have lhs := add_le_add a.single
    (mul_le_mul b.blank a.ending (sub_nonneg.mpr d) (pos _))
  have rhs := mul_le_mul lhs a.available x
    (add_nonneg (pos _) (mul_nonneg (pos _) (pos _)))
  have e := mul_nonneg (mul_nonneg (pos 1) (add_nonneg (pos 2) (pos 4))) (sub_nonneg.mpr d)
  apply mul_le_mul_of_nonneg_left _ (pos (j+61))
  linarith only [rhs,e]

theorem ending_lower (pos : ∀ k, 0 ≤ z k) (a : Counts z i j) (b : Counts z j i)
    (d : z (i+61) ≤ z (i+29)) :
    5/4*(z 2-z 3-z (i+29))*z (j+61)*(z (i+29)-z (i+61)) ≤ ending z i j := by
  have c : 5/4*(z (i+29)-z (i+61)) ≤ (10248*z (i+30)+5000*z (i+60))/4000 := by
    linarith only [pos (i+30),a.split]
  have v := mul_le_mul a.outside b.tail (pos _) (pos _)
  have w := mul_le_mul v c (mul_nonneg (by norm_num) (sub_nonneg.mpr d))
    (mul_nonneg (pos _) (pos _))
  unfold ending
  linarith only [w]

theorem tangent {t n m r s : ℝ} (tn : 0 ≤ t) (a : t ≤ r) (b : t ≤ s)
    (hn : 0 ≤ n) (hm : 0 ≤ m) :
    (19/50*t-361/5000)*(n*n+n*m+m*m) ≤
      (n*n*(s*s)+n*m*(r*s)+m*m*(r*r))/2 := by
  have u : 19/25*t-361/2500 ≤ t*t := by linarith only [sq_nonneg (t-19/50)]
  have p := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul b b tn (tn.trans b)))
    (mul_nonneg hn hn)
  have q := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul a b tn (tn.trans a)))
    (mul_nonneg hn hm)
  have d := mul_le_mul_of_nonneg_left (u.trans (mul_le_mul a a tn (tn.trans a)))
    (mul_nonneg hm hm)
  linarith only [p,q,d]

end Merge

end
end HP3D.Profile.Compact
