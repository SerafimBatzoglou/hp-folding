module

public import FccHP.ProtectFeasible

/-! Any solution matches the sent polynomial after multiplication by
its locator. There are more correct evaluation points than the degree. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}

variable [DecidableEq K]


omit [DecidableEq K] in
theorem agrees_on {p : K[X]} {A : Finset (Fin q)}
    (low : p.natDegree < A.card) (h : ∀ i ∈ A, eval (number i) p = 0) : p = 0 := by
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero p (f := fun i : ↥A => number i)
  · exact fun _ _ e => Subtype.ext (number.injective e)
  · exact fun i => h i i.property
  rwa [Fintype.card_coe]

omit [DecidableEq K] in
theorem diff_low (pos : 0 < t) (s : Answer K t e) (f : Fin t → K) :
    (coefficients (num s) - coefficients f * coefficients (den s)).natDegree < t+e := by
  refine (natDegree_sub_le _ _).trans_lt (max_lt ?_ (natDegree_mul_le.trans_lt ?_))
  · have := small_degree (num s)
    omega
  have := small_degree f
  have := small_degree (den s)
  omega

theorem identity (pos : 0 < t) (space : t+2*e ≤ q) (few : hammingDist (samples number f) y ≤ e)
    {s : Answer K t e} (ok : Linear.Solution (equations number t e y) s) :
    coefficients (num s) = coefficients f * coefficients (den s) := by
  let A := Finset.univ.filter (fun i => ¬samples number f i ≠ y i)
  have bound : t+e ≤ A.card := by
    have c := Finset.card_filter_add_card_filter_not (s := Finset.univ)
      (fun i => samples number f i ≠ y i)
    rw [Finset.card_univ,Fintype.card_fin] at c
    change hammingDist (samples number f) y + A.card = q at c
    omega
  apply sub_eq_zero.mp
  apply agrees_on (number := number) ((diff_low pos s f).trans_le bound)
  intro i h
  have good : value f (number i) = y i := not_not.mp (Finset.mem_filter.mp h).2
  rw [eval_sub,eval_mul,← value_eq,← value_eq,← value_eq,good,((equations_iff s).mp ok).2,sub_self]

omit [DecidableEq K] in
theorem den_nonzero {s : Answer K t e} (ok : Linear.Solution (equations number t e y) s) :
    coefficients (den s) ≠ 0 := by
  intro z
  have h := ((equations_iff s).mp ok).1
  rw [← read_coefficient (den s) (Fin.last e),z,coeff_zero] at h
  exact zero_ne_one h

end FccHP.Protect
