module
public import TriAPX.TestBox

/-! Clearance for entire raised cell rectangles and all low runs,
including polar connectors. Apply it to the actual test paths. -/
@[expose] public section
namespace TriAPX.Patch
open Formula Dimensions

namespace Dimensions
variable (P : Dimensions)

theorem rowHeights {i : ℕ} (h : i ≤ P.q+1) :
    P.height i + P.layer ≤ -2*P.M-2*P.T ∧
    P.height i + P.lift i + 3*P.m ≤ P.top := by
  have := P.liftBound h
  have := P.layerFit
  have := P.sizes
  have u := le_mul_of_one_le_left P.sizes.1.le (show 1 ≤ 1+(i : ℤ) by omega)
  rw [add_mul,one_mul] at u
  unfold height top band
  rw [add_mul]
  omega

private theorem centers {s M j k x : ℤ} (p : 0 < s) (g : M = 100*s)
    (sep : j+1 ≤ k ∨ k+101 ≤ j) (near : 4*|x-j*s| ≤ s)
    (band : k*s-s/4 ≤ x ∧ x ≤ k*s+M+s/4) : False := by
  rcases sep with e|e
  · have := mul_le_mul_of_nonneg_right e p.le
    rw [add_mul,one_mul] at this
    rw [abs_eq_max_neg] at near
    omega
  have := mul_le_mul_of_nonneg_right e p.le
  rw [add_mul] at this
  rw [abs_eq_max_neg] at near
  omega

theorem highGap {j k x : ℤ} (sep : j+1 ≤ k ∨ k+101 ≤ j)
    (near : 4*|x-j*P.step| ≤ P.step)
    (band : k*P.step-P.step/4 ≤ x ∧ x ≤ k*P.step+P.M+P.step/4) : False :=
  centers P.grid.2.2 P.grid.1 sep near band

end Dimensions

namespace Single
variable (A : Single) (a : Assignment A.v) (i : Fin A.P.N) {z : Site}

theorem clearHigh {j : ℤ} (h : j ∈ A.raised a)
    (near : 4*|z.1-j*A.P.step| ≤ A.P.step) (y : z.2 ≤ A.P.top) :
    ¬ (A.supplyRun a i).visits z :=
  fun m => A.P.highGap (A.highClear a h i) near (A.supplyBand a i m y)

theorem clearLow (y : z.2 ≤ -2*A.P.M-2*A.P.T) :
    ¬ (A.supplyRun a i).visits z := by
  intro m
  have := (A.supplyBox a i m).2.1
  have := A.P.tiny
  omega

theorem avoidsTest (u : Request A.n) (h : (A.testRun a u).visits z) :
    ¬ (A.supplyRun a i).visits z := by
  obtain ⟨x,_,y,_⟩ := A.testBox a u h
  have g := A.P.rowHeights (i := (A.lane u).i) ((A.lane u).valid.2.trans (Nat.le_succ _))
  unfold altitude thick at y
  cases e : A.F.skip a u
  · simp only [e,Bool.false_eq_true,ite_false] at y
    exact A.clearHigh a i ((A.high_iff a u).mpr e) (by have := A.P.grid.2.2; omega)
      (y.trans g.2)
  simp only [e,ite_true,add_zero] at y
  exact A.clearLow a i (y.trans g.1)

theorem gateDisjoint {j : Fin A.P.N} (ne : i ≠ j) (u : (A.supplyRun a i).visits z)
    (v : (A.supplyRun a j).visits z) : False := by
  have r := (A.supplyBox a i u).1
  have s := (A.supplyBox a j v).1
  have := A.P.sizes
  have := A.P.tiny
  unfold Dimensions.gate at r s
  rw [abs_le] at r s
  rcases lt_or_gt_of_ne ne with h|h
  · have := A.P.columnGap (Fin.lt_def.mp h); omega
  have := A.P.columnGap (Fin.lt_def.mp h); omega

end Single
end TriAPX.Patch
