module

public import FccHP.ProtectWelch

/-! Choose the true polynomial times the padded locator. This is only
a proof of feasibility. The solver does not know the erroneous indices. -/
@[expose] public section
namespace FccHP.Protect
open Polynomial Coding
variable {K : Type} [Field K] {q t e : ℕ} {f : Fin t → K}
  {number : Fin q ≃ K} {y : Fin q → K}

variable [DecidableEq K]

def samples (number : Fin q ≃ K) (f : Fin t → K) (i : Fin q) := value f (number i)

theorem feasible (pos : 0 < t) (few : hammingDist (samples number f) y ≤ e) :
    ∃ s, Linear.Solution (equations number t e y) s := by
  let B := Finset.univ.filter (fun i => samples number f i ≠ y i)
  let E := locator number B e
  let N := coefficients f * E
  have monic : E.Monic := locator_monic _ _ _
  have ed : E.natDegree = e := locator_degree number B few
  have nd : N.natDegree < t+e := by
    refine natDegree_mul_le.trans_lt ?_
    have := small_degree f
    omega
  let s : Answer K t e := Sum.elim (fun i => N.coeff i.val) (fun i => E.coeff i.val)
  refine ⟨s,(equations_iff s).mpr ⟨?_,?_⟩⟩
  · change E.coeff e = 1
    rw [← ed,monic.coeff_natDegree]
  intro i
  have nu : coefficients (num s) = N := truncate_eq nd
  have de : coefficients (den s) = E := truncate_eq (by omega : E.natDegree < e+1)
  rw [value_eq,value_eq,nu,de,show N = coefficients f * E from rfl,eval_mul]
  by_cases h : samples number f i = y i
  · rw [← value_eq]
    exact congrArg (· * eval (number i) E) h
  have z : eval (number i) E = 0 := locator_zero _ _ _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
  rw [z,mul_zero,mul_zero]

def solve (number : Fin q ≃ K) (t e : ℕ) (y : Fin q → K) : Answer K t e :=
  Linear.solve finSumFinEquiv.symm (equations number t e y)

theorem solved (pos : 0 < t) (few : hammingDist (samples number f) y ≤ e) :
    Linear.Solution (equations number t e y) (solve number t e y) := by
  obtain ⟨s,h⟩ := feasible pos few
  exact Linear.solve_ok _ h

end FccHP.Protect
