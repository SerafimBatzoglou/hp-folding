module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.FieldTheory.Finite.Basic

/-! A coefficient array encodes a polynomial of degree at most
t-1. Specializing a polynomial matrix to a Vandermonde matrix
certifies injectivity over the original polynomial ring. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}

noncomputable def coefficients (v : Fin t → K) : K[X] :=
  ∑ j : Fin t, C (v j) * X^j.val

theorem read_coefficient (v : Fin t → K) (i : Fin t) :
    (coefficients v).coeff i.val = v i := by
  simp [coefficients,← Fin.ext_iff]

theorem small_degree (v : Fin t → K) :
    (coefficients v).natDegree ≤ t-1 := by
  apply natDegree_sum_le_of_forall_le
  intro j _
  exact (natDegree_C_mul_X_pow_le _ _).trans (by omega)

theorem polynomial_matrix_injective (M : Matrix (Fin a) (Fin a) K[X])
    (φ : K[X] →+* E) (v : Fin a → E) (inj : Function.Injective v)
    (special : ∀ i j, φ (M i j) = v i ^ j.val) : Function.Injective M.mulVec := by
  apply Matrix.mulVec_injective_of_det_ne_zero
  have eq : φ.mapMatrix M = Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_apply]
    exact special i j
  intro bad
  apply (Matrix.det_vandermonde_ne_zero_iff.mpr inj)
  rw [← eq,← φ.map_det,bad,map_zero]

end FccHP.Coding
