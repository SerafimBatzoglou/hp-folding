module

public import FccHP.Specialize

/-! The row evaluations of an invertible polynomial matrix determine
the coefficient array whenever each row has degree below the field size. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}

variable [Fintype K] {M : Matrix (Fin a) (Fin a) K[X]}

omit [Fintype K] in
theorem row_degree (p : Fin a → Fin t → K)
    (small : ∀ i j, (M i j).natDegree ≤ d) (i : Fin a) :
    (M.mulVec (fun j => coefficients (p j)) i).natDegree ≤ d+(t-1) := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  exact Polynomial.natDegree_mul_le.trans (Nat.add_le_add (small i j) (small_degree _))

theorem recover_array (inj : Function.Injective M.mulVec)
    (small : ∀ i j, (M i j).natDegree ≤ d) (bound : d+t ≤ Fintype.card K)
    {p q : Fin a → Fin t → K}
    (eq : ∀ i y, eval y (M.mulVec (fun j => coefficients (p j)) i) =
      eval y (M.mulVec (fun j => coefficients (q j)) i)) : p = q := by
  by_cases z : t = 0
  · subst t
    funext i j
    exact j.elim0
  have same : (fun j => coefficients (p j)) = (fun j => coefficients (q j)) := by
    apply inj
    funext i
    apply sub_eq_zero.mp
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _ (Function.injective_id)
    · intro y
      rw [Polynomial.eval_sub,eq,sub_self]
    · exact (Polynomial.natDegree_sub_le _ _).trans_lt
        ((max_le (row_degree p small i) (row_degree q small i)).trans_lt (by omega))
  funext i j
  rw [← read_coefficient (p i) j,← read_coefficient (q i) j,congrFun same i]

end FccHP.Coding
