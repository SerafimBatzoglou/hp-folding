module

public import CubicHP.Specialize
public import Mathlib.Algebra.Polynomial.OfFn
public import Mathlib.Algebra.Polynomial.Roots

/-! Coefficient vectors give scalar-valued tests of an output symbol.
    Agreement on all outputs forces agreement of polynomial rows. -/
@[expose] public section
namespace CubicHP.Code
open Polynomial
variable {F : Type} [Field F] [DecidableEq F] {a b q k : ℕ}

def coefficients (c : Fin a → Fin b → F) (j : Fin a) := ofFn b (c j)

theorem coeff_inj : Function.Injective (coefficients (F := F) (a := a) (b := b)) :=
  fun _ _ h => funext fun j => injective_ofFn b (congrFun h j)

variable (M : Matrix (Fin a) (Fin a) F[X])

theorem row_degree (c : Fin a → Fin b → F) (pos : 0 < b) (le : b+k ≤ q)
    (deg : ∀ i j, (M i j).natDegree ≤ k) (i : Fin a) :
    (M.mulVec (coefficients c) i).natDegree < q := by
  change (∑ j, M i j * ofFn b (c j)).natDegree < q
  have aux (j : Fin a) : (M i j * ofFn b (c j)).natDegree ≤ q-1 := by
    refine natDegree_mul_le.trans ?_
    have := ofFn_natDegree_lt pos (c j)
    have := deg i j
    omega
  have h := natDegree_sum_le_of_forall_le Finset.univ _ (fun j _ => aux j)
  exact Nat.lt_of_le_of_lt h (by omega)

variable {B : Type}

noncomputable def observe (read : B → Fin a → F) (port : B → F) (s : Finset B)
    (c : Fin a → Fin b → F) (x : ↥s) :=
  ∑ j, read x j * (ofFn b (c j)).eval (port x)

theorem observe_eq {read : B → Fin a → F} {port : B → F} {s : Finset B}
    (c : Fin a → Fin b → F) (x : ↥s) (i : Fin a) (y : F)
    (p : port x = y) (r : ∀ j, read x j = (M i j).eval y) :
    observe read port s c x = (M.mulVec (coefficients c) i).eval y := by
  change _ = (∑ j, M i j * ofFn b (c j)).eval y
  simp only [observe,p,r,eval_finsetSum,eval_mul]

end CubicHP.Code
