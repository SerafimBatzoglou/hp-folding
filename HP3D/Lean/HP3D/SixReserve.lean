module

public import HP3D.SixFinite

/-! Place the row widths on a common integer scale, reserving space for all shifts and both flanks. -/
@[expose] public section
namespace HP3D.Profile.Runs
open Finset Filter Topology
open scoped Classical


namespace Tiles
open Grid Lower FccHP Returns.Layout

open Returns Columns Parse Accounts Pads
noncomputable section
namespace Sweep

variable {t : Sample} {B L d : ℕ} {δ χ : ℝ}

theorem reserve (z : 10 ≤ δ*t.n) (a : 0 < δ) (b : δ ≤ 1/1000)
    (e : B=t.n*t.span) (f : d=⌊δ*B⌋₊) : 10*t.span ≤ d ∧ 1000*d ≤ B ∧ (d:ℝ) ≤ δ*B := by
  have u := Nat.floor_le (show 0 ≤ δ*B by positivity)
  rw [← f] at u
  refine ⟨?_,?_,u⟩
  · rw [f]
    apply Nat.le_floor
    rw [e]
    push_cast
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right z (by positivity)
  have h : (1000:ℝ)*d ≤ B := by
    linarith only [u,mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) B)]
  exact_mod_cast h

theorem center (c : 1/42 < χ) (l : 980*d ≤ L) : 3*d ≤ ⌊(L:ℝ)*χ⌋₊ := by
  apply Nat.le_floor
  push_cast
  have h : (980:ℝ)*d ≤ L := by exact_mod_cast l
  linarith only [h,mul_le_mul_of_nonneg_left c.le (Nat.cast_nonneg (α:=ℝ) L),
    Nat.cast_nonneg (α:=ℝ) d]

theorem width_bounds {H s x : ℕ} (a : 0 < δ) (l : L ≤ B) (z : s+2 ≤ 2*d)
    (c : 1/42 < χ) (e : H=⌊(L:ℝ)*χ⌋₊) (f : d=⌊δ*B⌋₊)
    (h : |(x:ℝ)-L*χ| ≤ δ*L) : H-2*d ≤ x ∧ x+s ≤ H+4*d := by
  have p : 0 ≤ χ := by linarith
  have i := Nat.floor_le (show 0 ≤ (L:ℝ)*χ by positivity)
  have j := Nat.lt_floor_add_one ((L:ℝ)*χ)
  have k := Nat.lt_floor_add_one (δ*B)
  rw [← e] at i j
  rw [← f] at k
  have b := mul_le_mul_of_nonneg_left (Nat.cast_le (α:=ℝ) |>.mpr l) a.le
  obtain ⟨u,v⟩ := abs_le.mp h
  have w : H < x+d+1 := by
    have : (H:ℝ) < x+d+1 := by linarith only [u,i,k,b]
    exact_mod_cast this
  have y : x < H+d+2 := by
    have : (x:ℝ) < H+d+2 := by linarith only [v,j,k,b]
    exact_mod_cast this
  omega

end Sweep
end

end Tiles

end HP3D.Profile.Runs
