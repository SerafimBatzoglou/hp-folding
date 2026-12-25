module

public import FccHP.ProtectSolve
public import FccHP.ProtectBlocks

/-! A monic locator of the specified degree annihilates all error
positions. We only use the locator for the existence argument. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}

def value (f : Fin t → K) (z : K) := ∑ j, z^j.val*f j

theorem value_eq (f : Fin t → K) (z : K) : value f z = eval z (coefficients f) := by
  simp only [value,coefficients,eval_finsetSum,eval_mul,eval_C,eval_pow,eval_X]
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem truncate_eq {P : K[X]} (h : P.natDegree < t) :
    coefficients (fun i : Fin t => P.coeff i.val) = P := by
  ext j
  by_cases e : j < t
  · exact read_coefficient (fun i : Fin t => P.coeff i.val) ⟨j,e⟩
  rw [coeff_eq_zero_of_natDegree_lt (small_degree _ |>.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt (by omega)]

noncomputable def locator (number : Fin q ≃ K) (s : Finset (Fin q)) (e : ℕ) : K[X] :=
  (∏ i ∈ s, (X-C (number i))) * X^(e-s.card)

theorem locator_monic (number : Fin q ≃ K) (s : Finset (Fin q)) (e : ℕ) :
    (locator number s e).Monic := (monic_prod_X_sub_C _ _).mul (monic_X_pow _)

theorem locator_degree (number : Fin q ≃ K) (s : Finset (Fin q)) (h : s.card ≤ e) :
    (locator number s e).natDegree = e := by
  rw [locator,natDegree_mul (monic_prod_X_sub_C _ _).ne_zero (monic_X_pow _).ne_zero,
    natDegree_finsetProd_X_sub_C_eq_card,natDegree_X_pow]
  omega

theorem locator_zero (number : Fin q ≃ K) (s : Finset (Fin q)) (e : ℕ)
    {i : Fin q} (h : i ∈ s) : eval (number i) (locator number s e) = 0 := by
  rw [locator,eval_mul,eval_prod,Finset.prod_eq_zero h (by simp),zero_mul]

end FccHP.Protect
