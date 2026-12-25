module

public import HP3D.CompactSixRows

/-! Scalar lower bounds for recovered terms and the common shifted payment. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Six

def H (t p n : ℝ) := 2*t*p-t^2+(t-271/4000)*n

theorem H_le (t : ℝ) {p n : ℝ} (q : 0 ≤ n) (u : n ≤ 271/1000) :
    H t p n ≤ p*(p+n) := by
  unfold H
  have a := mul_nonneg q (sub_nonneg.mpr u)
  linarith only [a,sq_nonneg (p+n/2-t)]

def T (a p : ℝ) := 2*a*p-a^2

theorem T_le (a : ℝ) {p v : ℝ} (n : 0 ≤ p) (h : p ≤ v) : T a p ≤ p*v := by
  unfold T
  linarith only [sq_nonneg (p-a),mul_le_mul_of_nonneg_left h n]

def K (b x Z m M : ℝ) :=
  b*(2*Z+m-M)-b^2-(271/1000*m+x*M)/4

theorem K_le (b : ℝ) {x Z m M a : ℝ}
    (z : 0 ≤ Z) (n : 0 ≤ m) (u : m ≤ 271/1000)
    (v : 0 ≤ M) (w : M ≤ x) (t : Z+m-M ≤ a) :
    K b x Z m M ≤ Z*a := by
  have h := mul_nonneg n (sub_nonneg.mpr u)
  have g := mul_nonneg v (sub_nonneg.mpr w)
  unfold K
  linarith only [h,g,mul_nonneg n v,sq_nonneg (Z+(m-M)/2-b),mul_le_mul_of_nonneg_left t z]

def W (ρ x n m : ℝ) := 3-9/2*x-(n+m)/2+T ρ x

theorem W_pos {ρ x n m : ℝ} (p : 0 ≤ ρ) (c : ρ ≤ 1/4)
    (h : 0 ≤ x) (w : x ≤ 271/1000) (a : n ≤ x) (b : m ≤ x) :
    0 < W ρ x n m := by
  unfold W T
  linarith only [a,b,w,mul_nonneg p h,mul_nonneg p (sub_nonneg.mpr c),c]

theorem W_le (ρ : ℝ) {x n m b : ℝ} (x0 : 0 ≤ x) (n0 : 0 ≤ n) (u : 1 ≤ b+2*x+m) :
    W ρ x n m ≤ 3/2*(1-x)+1/2*b+1/2*(1-x)*((1-x-n)+(1-x)) := by
  unfold W T
  linarith only [u,mul_nonneg x0 n0,sq_nonneg (x-ρ)]

theorem losses {α β γ a b c L : ℝ} (h : 0 ≤ α) (k : 0 ≤ β) (h' : c ≤ a) (k' : b ≤ a)
    (w : 0 ≤ a) (q : γ+α+β ≤ L) :
    γ*a+α*c+β*b ≤ L*a := by
  linarith only [mul_le_mul_of_nonneg_right q w,mul_le_mul_of_nonneg_left h' h,
    mul_le_mul_of_nonneg_left k' k]

end Six

end
end HP3D.Profile.Compact
