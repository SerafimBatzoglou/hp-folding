module

public import FccHP.RecoverArray

/-! Count the coefficient arrays by their restrictions to the
distinct output symbols. Repeated evaluations are stored only once. -/
@[expose] public section
namespace FccHP.Coding
open Polynomial Matrix
variable {K E : Type} [Field K] [Field E] {a t d k : ℕ}

variable [Fintype K] {M : Matrix (Fin a) (Fin a) K[X]} {ι : Type}

/-- Each output determines the evaluation point and all monomial
values used to evaluate the matrix product at that point. -/
theorem output_count (inj : Function.Injective M.mulVec)
    (small : ∀ i j, (M i j).natDegree ≤ d) (S : Finset ι)
    (output : Fin a → K → ι) (hits : ∀ i y, output i y ∈ S)
    (point : ι → K) (weight : ι → Fin a → K)
    (atPoint : ∀ i y, point (output i y) = y)
    (atWeight : ∀ i y j, weight (output i y) j = eval y (M i j)) :
    a * (Fintype.card K - d) ≤ S.card := by
  by_cases lo : d ≤ Fintype.card K
  · let b := Fintype.card K - d
    let send := fun (p : Fin a → Fin b → K) (s : ↥S) =>
      ∑ j, weight s.val j * eval (point s.val) (coefficients (p j))
    have atRow (p : Fin a → Fin b → K) (i : Fin a) (y : K) :
        send p ⟨output i y,hits i y⟩ = eval y (M.mulVec (fun j => coefficients (p j)) i) := by
      simp only [send,atPoint,atWeight,Matrix.mulVec,dotProduct,eval_finsetSum,eval_mul]
    have unique : Function.Injective send := by
      intro p q same
      apply recover_array inj small (by dsimp [b]; omega)
      intro i y
      rw [← atRow,← atRow,same]
    classical
    have card := Fintype.card_le_of_injective _ unique
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe,← Nat.pow_mul] at card
    rw [Nat.mul_comm]
    exact (Nat.pow_le_pow_iff_right (Fintype.one_lt_card)).mp card
  · rw [Nat.sub_eq_zero_of_le (by omega : Fintype.card K ≤ d),mul_zero]
    exact Nat.zero_le _

end FccHP.Coding
