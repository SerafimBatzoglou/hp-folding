module

public import CubicHP.Eliminate
public import CubicHP.Reconstruct

/-! Coefficient arrays for the two unknown polynomials. The leading
    one of the error locator is implicit, including when e is zero. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] {e : ℕ}
def evaluate (x : Fin e → F) (a : F) := ∑ i, a^i.val * x i

theorem evaluate_eq (x : Fin e → F) (a : F) : evaluate x a = (ofFn e x).eval a := by
  rw [evaluate,ofFn_eq_sum_monomial,eval_finsetSum]
  exact Finset.sum_congr rfl fun i _ => by rw [eval_monomial,mul_comm]

noncomputable def leading (x : Fin e → F) : F[X] := X^e + ofFn e x

theorem leading_shape (x : Fin e → F) : (leading x).Monic ∧ (leading x).natDegree = e := by
  have hi : (leading x).natDegree ≤ e := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro i h
    rw [leading,coeff_add,coeff_X_pow,ofFn_coeff_eq_zero_of_ge x h.le,ite_eq_right h.ne',zero_add]
  have top : (leading x).coeff e = 1 := by
    rw [leading,coeff_add,coeff_X_pow_self,ofFn_coeff_eq_zero_of_ge x le_rfl,add_zero]
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one e hi top,
    natDegree_eq_of_le_of_coeff_ne_zero hi (by rw [top]; exact one_ne_zero)⟩

theorem leading_eq {P : F[X]} (m : P.Monic) (d : P.natDegree = e) :
    leading (toFn e P) = P := by
  ext i
  rw [leading,coeff_add,coeff_X_pow]
  rcases lt_trichotomy i e with h|rfl|h
  · rw [ofFn_coeff_eq_val_of_lt _ h,ite_eq_right h.ne,zero_add]
    rfl
  · rw [ofFn_coeff_eq_zero_of_ge _ le_rfl,ite_eq_left rfl,add_zero]
    exact d ▸ m.coeff_natDegree.symm
  · rw [ofFn_coeff_eq_zero_of_ge _ h.le,ite_eq_right h.ne',zero_add,
      coeff_eq_zero_of_natDegree_lt (d.trans_lt h)]

end CubicHP.Witness
