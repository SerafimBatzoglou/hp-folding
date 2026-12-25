module

public import HP3D.DepthRaw

/-! Bound every finite loss in terms of the margin, a single slot and the tolerance times the sample size. -/
@[expose] public section
namespace HP3D.Profile.Runs.Depth
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

theorem loss {n B D M P k q χ δ E : ℝ}
    (a : 0 ≤ n) (b : 0 ≤ B) (c : 0 ≤ D) (e : 0 ≤ P) (f : 0 ≤ δ)
    (g : 0 ≤ E) (h : E ≤ 64) (j : k ≤ 20) (x : n*q=B)
    (y : n ≤ B) (z : M ≤ B) (l : D ≤ 2*B) (t : M*χ ≤ D + 2*P + δ*B) (u : 1 ≤ n) :
    2*n*M*χ*E - 2*(n-1)*D*(E-(6*k+7)*δ) + n*(4*(k+1)+4*M*δ+4*(P+q)) ≤
      700*(n*P+B+δ*n*B) := by
  have w : n*M*χ-(n-1)*D ≤ 2*n*P+δ*n*B+2*B := by
    linarith only [mul_le_mul_of_nonneg_left t a,l]
  have p : (n-1)*D*(6*k+7) ≤ 254*n*B := by
    have r : 0 ≤ n-1 := by linarith
    have m := mul_le_mul_of_nonneg_left (show 6*k+7 ≤ 127 by linarith only [j])
      (show 0 ≤ (n-1)*D by positivity)
    linarith only [m,mul_le_mul_of_nonneg_left l a,c]
  have i := mul_le_mul w h g (show 0 ≤ 2*n*P+δ*n*B+2*B by positivity)
  linarith only [i,x,y,mul_le_mul_of_nonneg_right p f,mul_le_mul_of_nonneg_left j a,
    mul_le_mul_of_nonneg_left z (show 0 ≤ δ*n by positivity),b,
    show 0 ≤ n*P by positivity,show 0 ≤ δ*n*B by positivity]

variable {t : Sample} {j B M P W w s : ℕ} {χ V δ : ℝ} {p : ℕ → ℝ}
  {a b : Gaps} {f : Bool}

theorem Input.finite (d : Input t j χ V p δ B M P W w s) :
    2*(t.n*(M:ℝ)*(V-δ)) ≤ HP3D.value t.n t.block + 700*Sweep.noise t.n P B δ := by
  have y := d.high
  have n : 1 ≤ t.n := by omega
  have e : (t.n:ℝ)*t.span=B := by exact_mod_cast d.exact_width.symm
  have u : t.n ≤ B := by
    rw [d.exact_width]
    exact Nat.le_mul_of_pos_right _ (Nat.mul_pos n t.mpos)
  obtain ⟨g,r⟩ := total_bounds d.depth d.prob
  obtain ⟨m,w'⟩ := d.strip_bounds
  have h := loss (Nat.cast_nonneg t.n) (Nat.cast_nonneg B) (Nat.cast_nonneg (strip W w).card)
    (Nat.cast_nonneg P) d.pos.le g r
    (show ((key j).k:ℝ) ≤ 20 by exact_mod_cast d.depth) e
    (Nat.cast_le.mpr u) (Nat.cast_le.mpr (by have := d.layout; omega)) (by exact_mod_cast m)
    w' (by exact_mod_cast n)
  have z := d.raw
  rw [Nat.cast_sub n,Nat.cast_one] at z
  unfold fee at z
  unfold Sweep.noise
  have := d.pos
  linarith only [h,z,show 0 ≤ t.n*(M:ℝ)*δ by positivity]

end

end HP3D.Profile.Runs.Depth
