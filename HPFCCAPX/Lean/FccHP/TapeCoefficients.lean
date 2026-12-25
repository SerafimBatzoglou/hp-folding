module

public import FccHP.TapeBasic

/-! Read any coefficient with zero extension. Truncation after cancellation leaves the polynomial unchanged. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

theorem coeff (a : List K) (i : ℕ) : (poly a).coeff i = a[i]?.getD 0 := by
  induction a generalizing i with
  | nil => simp [poly]
  | cons x a ih =>
    cases i with
    | zero => simp [poly]
    | succ i => simp [poly,coeff_mul_X,ih]

theorem zero_at (p : a.length ≤ n) : (poly a).coeff n = 0 := by
  simp [coeff,List.getElem?_eq_none p]

theorem trunc (a : List K) (p : ∀ j ≥ n, (poly a).coeff j = 0) :
    poly (a.take n) = poly a := by
  ext i
  by_cases e : i < n
  · simp [coeff,e]
  rw [p i (by omega)]
  exact zero_at (by simp; omega)

theorem input (v : Fin n → K) : poly (List.ofFn v) = coefficients v := by
  ext i
  by_cases h : i < n
  · rw [coeff]
    exact (show (List.ofFn v)[i]?.getD 0 = v ⟨i,h⟩ by simp [h]).trans
      (read_coefficient _ ⟨i,h⟩).symm
  rw [zero_at (by simp; omega)]
  simp [coefficients,show ∀ j : Fin n, i ≠ j.val from fun _ => by omega]
end FccHP.Tape
