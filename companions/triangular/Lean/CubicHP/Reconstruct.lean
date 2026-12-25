module

public import CubicHP.Locator

/-! Every solution of the equations gives the original polynomial.
    The actual error positions appear only in the proof. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] {d e : ℕ}

theorem unique_product {P E N : F[X]} {y : F → F}
    (degree : P.natDegree < d) (space : d + 2*e ≤ Fintype.card F)
    (few : (errors y P).card ≤ e) (h : Solves y d e E N) : N = E * P := by
  apply eq_of_natDegree_lt_card_of_eval_eq' N (E*P) (errors y P)ᶜ
  · intro a ha
    have same : y a = P.eval a := by simpa [errors] using ha
    rw [h.fits,eval_mul,same]
  · have deg : (E*P).natDegree ≤ E.natDegree + P.natDegree := natDegree_mul_le
    have := h.degree
    have := h.small
    rw [Finset.card_compl]
    omega

theorem unique_quotient {P E N : F[X]} {y : F → F}
    (degree : P.natDegree < d) (space : d + 2*e ≤ Fintype.card F)
    (few : (errors y P).card ≤ e) (h : Solves y d e E N) : N /ₘ E = P := by
  rw [unique_product degree space few h,mul_divByMonic_cancel_left _ h.monic]

structure Solver (F : Type) [Field F] (d e : ℕ) where
  solve : (F → F) → F[X] × F[X]
  valid : ∀ y, (∃ E N, Solves y d e E N) → Solves y d e (solve y).1 (solve y).2

noncomputable def reconstruct (S : Solver F d e) (y : F → F) :=
  (S.solve y).2 /ₘ (S.solve y).1

theorem reconstruct_eq (S : Solver F d e) {P : F[X]} {y : F → F}
    (degree : P.natDegree < d) (space : d + 2*e ≤ Fintype.card F)
    (few : (errors y P).card ≤ e) : reconstruct S y = P :=
  unique_quotient degree space few (S.valid y (solvable degree few))

end CubicHP.Witness
