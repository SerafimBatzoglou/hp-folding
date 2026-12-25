module

public import SquareHP.FrameCenters
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Use the largest even integer at most L/(16(k+1)). Every pass
    coordinate can use this same spacing. Quantify the slack after
    the rounding and after all straight-section displacement. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

def objectCount := s.m+2*s.q
def passStep : ℤ := 2*(s.lambdaZ/(32*((s.objectCount:ℤ)+1)))
def slack : ℤ := 1000*((s.groups:ℤ)+1)*s.wNat

theorem object_bounds : 1 ≤ s.objectCount ∧ s.objectCount ≤ 3*s.m := by
  have := s.enough
  have := s.pos
  unfold objectCount
  omega

theorem pass_even : s.passStep%2 = 0 := by unfold passStep; omega

theorem pass_round :
    16*((s.objectCount:ℤ)+1)*s.passStep ≤ s.lambdaZ ∧
      s.lambdaZ < 16*((s.objectCount:ℤ)+1)*(s.passStep+2) := by
  have p : 0 < 32*((s.objectCount:ℤ)+1) := by omega
  have u := Int.ediv_mul_le s.lambdaZ p.ne'
  have v := (Int.ediv_lt_iff_lt_mul p).mp (lt_add_one (s.lambdaZ/(32*((s.objectCount:ℤ)+1))))
  unfold passStep
  constructor
  · linarith only [u]
  linarith only [v]

theorem level_budget :
    10^12*((s.m:ℤ)+1)^2*s.wNat ≤ s.lambdaZ := by
  have e := pow_le_pow_right₀ (show 1 ≤ (s.m:ℤ)+1 by omega) (show 2 ≤ (34:ℕ) by decide)
  have b := mul_le_mul_of_nonneg_right e (Int.natCast_nonneg s.wNat)
  have c := mul_nonneg (sq_nonneg ((s.m:ℤ)+1)) (Int.natCast_nonneg s.wNat)
  unfold lambdaZ etaZ
  linarith only [b,c]

theorem pass_large : 10000*s.slack < s.passStep := by
  have k : 0 < (s.wNat:ℤ) := by have := s.big; omega
  have a : (s.groups:ℤ)+1 ≤ 40*((s.m:ℤ)+1) := by unfold groups; omega
  have b : (s.objectCount:ℤ)+1 ≤ 3*((s.m:ℤ)+1) := by have := s.object_bounds; omega
  have u := mul_le_mul_of_nonneg_right (mul_le_mul a b (by omega) (by omega)) k.le
  have v := mul_nonneg (sq_nonneg ((s.m:ℤ)+1)) k.le
  have high : 10000000*((s.groups:ℤ)+1)*s.wNat ≤ s.lambdaZ/(32*((s.objectCount:ℤ)+1)) := by
    apply (Int.le_ediv_iff_mul_le (by omega)).mpr
    linarith only [u,v,s.level_budget]
  have p := mul_pos (show 0 < (s.groups:ℤ)+1 by omega) k
  unfold passStep slack
  linarith only [p,high]

theorem slack_lower : 1000*(s.wNat:ℤ) ≤ s.slack := by
  have := le_mul_of_one_le_left (Int.natCast_nonneg s.wNat) (show 1 ≤ (s.groups:ℤ)+1 by omega)
  unfold slack
  rw [mul_assoc]
  omega

theorem step_size : 0 < s.extraStep ∧ s.extraStep ≤ 120*(s.wNat:ℤ) := by
  have := s.big
  unfold extraStep
  omega

theorem excess_bound {n : ℕ} (h : n ≤ s.groups) :
    0 ≤ (n:ℤ)*s.extraStep ∧ (n:ℤ)*s.extraStep+2*s.wNat < s.slack := by
  have a := mul_le_mul_of_nonneg_right (Int.ofNat_le.mpr h) s.step_size.1.le
  have b := mul_le_mul_of_nonneg_left s.step_size.2 (Int.natCast_nonneg s.groups)
  have p := mul_nonneg (Int.natCast_nonneg s.groups) (Int.natCast_nonneg s.wNat)
  have k : 0 < (s.wNat:ℤ) := by have := s.big; omega
  refine ⟨mul_nonneg (Int.natCast_nonneg _) s.step_size.1.le,?_⟩
  unfold slack
  linarith only [a,b,p,k]

end SquareHP.Rails.Size
