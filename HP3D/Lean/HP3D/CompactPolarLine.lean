module

public import HP3D.CompactPolarForms

/-! Reduce one row of a polarized quadratic to an exact packed linear form. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Polar
open HP3D.Wide AuditRow
open Dual (amount)
structure Pair where
  w : ℤ
  a : Dual.Form
  b : Dual.Form

def row (k n j : ℕ) : List Pair → Block
  | [] => blank
  | t::ts =>
    let x := coeff j t.a
    let y := coeff j t.b
    let tail := row k n j ts
    let left := if x = 0 then tail else (scale (t.w*x) (sparse k n t.b)).plus tail
    if y = 0 then left else (scale (t.w*y) (sparse k n t.a)).plus left

def line (j : ℕ) (z : ℕ → ℝ) : List Pair → ℝ
  | [] => 0
  | t::ts =>
    (t.w:ℝ)*coeff j t.b*amount z t.a + ((t.w:ℝ)*coeff j t.a*amount z t.b + line j z ts)

variable {k n : ℕ} {z : ℕ → ℝ}

theorem update {b : Block} {v : ℝ} (h : Valid k n z b v) (a : Dual.Form) (w m : ℤ) :
    Valid k n z (if m = 0 then b else (scale (w*m) (sparse k n a)).plus b)
      ((w:ℝ)*m*amount z a+v) := by
  split
  · subst m; simpa using h
  simpa only [Int.cast_mul] using ((sparse_valid a).mul (w*m)).add h

theorem row_valid (j : ℕ) (ts : List Pair) : Valid k n z (row k n j ts) (line j z ts) := by
  induction ts with
  | nil => exact zero
  | cons t ts ih =>
    exact update (update ih t.b t.w (coeff j t.a)) t.a t.w (coeff j t.b)

def bilinear (S : Finset ℕ) (z y : ℕ → ℝ) : List Pair → ℝ
  | [] => 0
  | t::ts =>
    (t.w:ℝ)*(inside S z t.a*amount y t.b+inside S z t.b*amount y t.a)+bilinear S z y ts

theorem row_sum (S : Finset ℕ) (z y : ℕ → ℝ) (ts : List Pair) :
    ∑ j ∈ S, z j*line j y ts = bilinear S z y ts := by
  induction ts with
  | nil => simp [line,bilinear]
  | cons t ts ih =>
    simp only [line,bilinear,mul_add,sum_add_distrib,ih,inside,sum_mul,mul_sum]
    rw [← add_assoc,← sum_add_distrib,← sum_add_distrib]
    congr 1
    exact sum_congr rfl fun j _ => by ring

end Polar
end
end HP3D.Profile.Compact
