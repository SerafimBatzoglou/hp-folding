module

public import SquareHP.WindowTime
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Exact integer dimensions of the five-lane adjustment. There is no
    rounding loss on the scale used by this word generator. -/
@[expose] public section
namespace SquareHP.Rails.Size
variable (s : Size)

def quarterZ := (s.unitZ/4).toNat
def depth := (s.lambdaZ/1000).toNat
def baseLimit : ℤ := 10^6*((s.m:ℤ)+1)^2*s.unitZ

theorem quarterZ_eq : 4*(s.quarterZ:ℤ) = s.unitZ ∧ 100 ≤ s.quarterZ := by
  have := s.unit_even
  have := s.eta_pos
  have := s.unit_lower
  unfold quarterZ
  omega

theorem depth_eq : 1000*(s.depth:ℤ) = s.lambdaZ ∧ 1 ≤ s.depth := by
  have h : s.etaZ % 100 = 0 := by
    unfold etaZ
    rw [mul_assoc]
    omega
  have := s.eta_pos
  unfold depth lambdaZ
  omega

theorem tick_lower : 10^15*((s.m:ℤ)+1)^6 ≤ s.tauZ := by
  have m : 1 ≤ (s.m:ℤ)+1 := by omega
  have w : 1 ≤ (s.wNat:ℤ) := by have := s.big; omega
  have a := pow_le_pow_right₀ m (show 6 ≤ (34:ℕ) by decide)
  have b := le_mul_of_one_le_right (pow_nonneg (show 0 ≤ (s.m:ℤ)+1 by omega) 34) w
  have c := pow_pos (show 0 < (s.m:ℤ)+1 by omega) 6
  unfold tauZ lambdaZ etaZ
  rw [mul_assoc ((10:ℤ)^67)]
  omega

theorem base_small : 10*s.baseLimit < s.J := by
  have t : 0 < s.tauZ := by have := s.eta_pos; unfold tauZ lambdaZ; omega
  have a := pow_pos (show 0 < (s.m:ℤ)+1 by omega) 6
  have h := s.tick_lower
  have b := mul_lt_mul_of_pos_right
    (show 100*(10^12*((s.m:ℤ)+1)^6) < s.tauZ by omega) t
  have c := mul_lt_mul_of_pos_left b (pow_pos (show 0 < (s.m:ℤ)+1 by omega) 2)
  rw [baseLimit,← s.tau_exact,J]
  linarith only [c]

theorem room : 4000*s.J ≤ s.lambdaZ*s.unitZ := by
  have a := pow_le_pow_right₀ (show 1 ≤ (s.m:ℤ)+1 by omega) (show 2 ≤ (6:ℕ) by decide)
  have b := mul_le_mul_of_nonneg_right a (sq_nonneg s.lambdaZ)
  have c := mul_nonneg (sq_nonneg ((s.m:ℤ)+1)) (sq_nonneg s.lambdaZ)
  rw [J,← s.tau_exact,tauZ]
  linarith only [b,c]

theorem capacity : s.J ≤ (s.quarterZ:ℤ)*s.depth := by
  have h := s.room
  rw [← s.quarterZ_eq.1,← s.depth_eq.1] at h
  linarith only [h]

theorem adjustment {base target : ℤ} (e : base % 2 = 0) (p : 0 ≤ base)
    (b : base ≤ s.baseLimit) (t : target % 2 = 0) (lo : s.J ≤ 2*target)
    (hi : target ≤ 2*s.J) :
    ∃ k : ℕ, k ≤ s.quarterZ*s.depth ∧ target = base+2*(k:ℤ) := by
  have := s.base_small
  have := s.capacity
  refine ⟨((target-base)/2).toNat,?_,by omega⟩
  rw [← Int.ofNat_le, Nat.cast_mul]
  omega

end SquareHP.Rails.Size
