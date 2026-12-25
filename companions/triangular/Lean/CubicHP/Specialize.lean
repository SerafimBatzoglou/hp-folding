module

public import CubicHP.CodedWord
public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.LinearAlgebra.Matrix.Nondegenerate

/-! The evaluation matrix of the squarefree products is injective
    over the polynomial ring. Specialize its determinant to the
    extension generator, where it is a Vandermonde determinant. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial
variable {F E : Type} [Field F] [Field E] {a : ℕ}

theorem specialize_injective (M : Matrix (Fin a) (Fin a) F[X]) (φ : F[X] →+* E)
    (v : Fin a → E) (inj : Function.Injective v)
    (special : ∀ i j, φ (M i j) = v i ^ j.val) : Function.Injective M.mulVec := by
  have eq : φ.mapMatrix M = Matrix.vandermonde v := by
    ext i j
    rw [Matrix.vandermonde_apply]
    exact special i j
  apply Matrix.mulVec_injective_of_det_ne_zero
  intro zero
  have ne := Matrix.det_vandermonde_ne_zero_iff.mpr inj
  exact ne (by rw [← eq,← RingHom.map_det,zero,map_zero])

end CubicHP.Code
