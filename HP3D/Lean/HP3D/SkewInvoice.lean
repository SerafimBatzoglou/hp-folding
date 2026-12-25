module

public import HP3D.SkewMoney

/-! One of two physical orientations of the shortened columns meets the affine bid if the across-band refund reaches the tangent. The boundary allowance is just three halves per panel. -/
@[expose] public section
namespace HP3D.Profile.Runs.Skew
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


noncomputable section

def pairs (l : List Bool) := near false l + far false false l

theorem choose_phase (l : List ℕ) :
    ∃ r, 577*holes (pattern r l) ≤
      386*l.countP nonsingle+15*l.countP active+208*requests true l+
      384*near false (pattern r l)+192 := by
  have g := phases l false false
  simp only [Bool.not_false,Bool.toNat_true] at g
  have := (both_eq l false true).2
  rcases le_total (near false (pattern false l)) (near false (pattern true l)) with h|h
  · exact ⟨true,by omega⟩
  exact ⟨false,by omega⟩

def tangent (l : List Bool) : ℝ := (holes l:ℝ)/4 - (l.length:ℝ)/64

def needed (l : List Bool) : ℝ :=
  21/2*l.length - 9*(holes l:ℝ) + pairs l + tangent l

theorem invoice (a : Gaps) :
    ∃ r, income Bid.skew.money a + chain (sizes 1 a) ≤
      needed (pattern r (sizes 1 a)) + 3/2 := by
  obtain ⟨r,d⟩ := choose_phase (sizes 1 a)
  let u := pattern r (sizes 1 a)
  have x : 2*near false u ≤ holes u + far false false u := by
    simpa using triples u false false
  have y : 2*u.length=chain (sizes 1 a)+(sizes 1 a).countP nonsingle+holes u := by
    unfold u chain
    rw [counts]; omega
  have h := Nat.cast_le (α:=ℝ) |>.mpr x
  have b := Nat.cast_le (α:=ℝ) |>.mpr d
  have c := congrArg (Nat.cast (R:=ℝ)) y
  push_cast at h b c
  refine ⟨r,?_⟩
  change _ ≤ needed u + _
  unfold needed tangent pairs
  rw [Nat.cast_add]
  unfold u at *
  linarith only [money a,h,b,c]

theorem tangent_lower (p n : ℝ) (h : 0 ≤ n) :
    n*(p/4-1/64) ≤ n*p^2 := by
  exact mul_le_mul_of_nonneg_left (by nlinarith only [sq_nonneg (p-1/8)]) h

end

end HP3D.Profile.Runs.Skew
