module
public import TriAPX.Clock

/-! Compare the six cumulative time offsets with the ideal side clocks.
Lift times before the first witness into the wrapping part. -/
@[expose] public section
namespace TriAPX.Stops
open Finset
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem discrepancy (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) :
    ∑ i, |W.gap i-R| ≤ 3000*d := by
  have := s.sizes
  have sub : ∑ i, |W.gap i-R| ≤ ∑ i, (W.gap i-R+480*d) := by
    apply sum_le_sum
    intro i _
    have := W.lower (by omega) i
    rw [abs_le]
    omega
  rw [sum_add_distrib,sum_sub_distrib,W.sum,sum_const,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul,nsmul_eq_mul] at sub
  omega

theorem phase (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) :
    near ((W.time i : ℤ)-W.time 0) (i.val*R) (3000*d) := by
  have t := W.discrepancy s per
  have sum6 (g : Ray → ℤ) :
      ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  have between (j : Ray) : -|W.gap j-R| ≤ W.gap j-R ∧ W.gap j-R ≤ |W.gap j-R| :=
    abs_le.mp le_rfl
  have err (j k : Ray) (e : j+1 = k) (ne : j ≠ 5) :
      -|W.gap j-R| ≤ (W.time k : ℤ)-W.time j-R ∧
      (W.time k : ℤ)-W.time j-R ≤ |W.gap j-R| := by
    have h : W.gap j = (W.time k : ℤ)-W.time j := by
      rw [gap,e,ite_eq_right ne,add_zero]
    exact (by simpa only [←h] using between j)
  have := err 0 1 rfl (by decide)
  have := err 1 2 rfl (by decide)
  have := err 2 3 rfl (by decide)
  have := err 3 4 rfl (by decide)
  have := err 4 5 rfl (by decide)
  have := abs_nonneg (W.gap 5-R)
  rw [sum6] at t
  fin_cases i <;> simp [near] <;> omega

end TriAPX.Stops
