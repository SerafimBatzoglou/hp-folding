module

public import FccHP.CompareCombine

/-! One amplification step doubles the proximity coefficient up to a fixed cap. -/
@[expose] public section
namespace FccHP.Compare
open Expander Mix Power Normalize
variable {V X I J A : Type} {m n N t : ℕ}

theorem diff_one [Fintype I] [Nonempty I] (f g : I → Table.Bit) :
    diff f g ≤ 1 := by
  rw [← avg_const (X := I) (1:ℚ)]
  apply avg_le
  intro i
  unfold Table.err
  split <;> norm_num

def next (t : ℕ) (a : ℚ) := min (2*a) (1/t)

def price (C L s : ℚ) := 6*C*L+5*s+2*L

theorem gain {a b δ u v x y z C L s T : ℚ}
    (hT : 0 < T) (cost : 3072*price C L s ≤ T)
    (hc : 0 ≤ C) (hl : 0 ≤ L) (hs : 0 ≤ s)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hd : 0 ≤ δ) (hx : 0 ≤ x) (hz : z ≤ 1)
    (hb : 0 ≤ b) (one : b ≤ 1) (twice : b ≤ 2*a) (cap : T*b ≤ 1)
    (old : a*x ≤ C*δ) (change : y ≤ C*δ + 5*s*u) (dist : z ≤ x+y)
    (power : min 1 (T*δ) ≤ L*(2*u)) (compress : u ≤ 3072*v) :
    b*z ≤ v := by
  apply le_of_mul_le_mul_left _ hT
  have pay : price C L s * u ≤ T*v := by
    have p : 0 ≤ price C L s := by unfold price; positivity
    linarith only [mul_le_mul_of_nonneg_left compress p,mul_le_mul_of_nonneg_right cost hv]
  apply le_trans _ pay
  unfold price
  rcases le_total 1 (T*δ) with h | h
  · rw [min_eq_left h] at power
    have r : T*b*z ≤ 1 := (mul_le_of_le_one_right (mul_nonneg hT.le hb) hz).trans cap
    linarith only [r,power,mul_nonneg (mul_nonneg hc hl) hu,mul_nonneg hs hu]
  rw [min_eq_right h] at power
  have p : b*x ≤ 2*(C*δ) := by
    linarith only [old,mul_le_mul_of_nonneg_right twice hx]
  have q : T*b*y ≤ T*C*δ + 5*s*u := by
    have l : T*b*(C*δ) ≤ T*(C*δ) := by
      exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hT.le one) (mul_nonneg hc hd)
    linarith only [l,mul_le_mul_of_nonneg_left change (mul_nonneg hT.le hb),
      mul_le_mul_of_nonneg_right cap (show 0 ≤ 5*s*u by positivity)]
  linarith only [q,mul_le_mul_of_nonneg_left p hT.le,mul_le_mul_of_nonneg_left power hc,
    mul_le_mul_of_nonneg_left dist (mul_nonneg hT.le hb),mul_nonneg hl hu]

end FccHP.Compare
