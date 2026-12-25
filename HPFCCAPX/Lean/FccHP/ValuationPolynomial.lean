module

public import FccHP.ValuationFamily

/-! A uniform monomial bound in the input, gate and value widths. Only the coefficient depends on the requested precision. -/
@[expose] public section
namespace FccHP.Valuation
open Verifier Protect
variable {X : Type} {k n t m z i : ℕ} {R : ℚ}

open Threshold

def factor (k L u : ℕ) := Test.coefficient k (2*4) (scale k L u) *
  (k*(8000^Iterate.exponent L*4000)+1)^4 + 4

def degree (L : ℕ) := (3*Iterate.exponent L + 3)*4

theorem work_eq (L t n m : ℕ) :
    work L (n+1+m+1) t = (8000^Iterate.exponent L*4000) * (t+n+m+3)^(3*Iterate.exponent L+3) := by
  rw [work,budget,show t+(n+1+m+1)+1 = t+n+m+3 by omega,← mul_assoc 2 4000,
    show 2*4000 = (8000 : ℕ) by decide,mul_pow,pow_add,pow_mul]
  exact mul_mul_mul_comm _ _ _ _

theorem monomial (k L u t n m : ℕ) :
    max 4 (bound (fun _ : Fin k => t) (fun _ => n+1+m+1) L u) ≤
      factor k L u * (t+n+m+3)^degree L := by
  let s := (t+n+m+3)^(3*Iterate.exponent L+3)
  have a : 0 < s := by unfold s; positivity
  have g : 1 ≤ s := a
  rw [factor,degree,pow_mul,add_mul]
  have last : 4 ≤ 4*s^4 := Nat.le_mul_of_pos_right _ (pow_pos a 4)
  refine max_le (last.trans (Nat.le_add_left _ _)) (le_trans ?_ (Nat.le_add_right _ _))
  simp only [bound,Finset.sum_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul,work_eq]
  rw [mul_assoc (Test.coefficient _ _ _),← mul_pow,add_mul,one_mul,mul_assoc k]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.add_le_add_left g _) _)
end FccHP.Valuation
