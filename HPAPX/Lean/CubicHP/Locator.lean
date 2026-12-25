module

public import CubicHP.BinaryBlocks

/-! The monic error locator padded to the full error budget
    provides a solution to the reconstruction equations. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

variable {F : Type} [Field F] [DecidableEq F] [Fintype F] {d e : ℕ}
def errors (y : F → F) (P : F[X]) := Finset.univ.filter (fun i => y i ≠ P.eval i)

structure Solves (y : F → F) (d e : ℕ) (E N : F[X]) : Prop where
  monic : E.Monic
  degree : E.natDegree = e
  small : N.natDegree < d+e
  fits : ∀ a, N.eval a = E.eval a * y a

omit [DecidableEq F] [Fintype F] in
theorem locator (A : Finset F) (bound : A.card ≤ e) :
    ∃ E : F[X], E.Monic ∧ E.natDegree = e ∧ ∀ a ∈ A, E.eval a = 0 := by
  let L := ∏ a ∈ A, (X - C a)
  have m : L.Monic := monic_prod_X_sub_C id A
  have size : L.natDegree = A.card := by
    rw [natDegree_prod_of_monic _ _ (fun a _ => monic_X_sub_C a)]
    simp
  have vanishes (a : F) (h : a ∈ A) : L.eval a = 0 := by
    rw [eval_prod]
    exact Finset.prod_eq_zero h (by simp)
  refine ⟨L * X^(e-A.card),m.mul (monic_X_pow _),?_,?_⟩
  · rw [m.natDegree_mul (monic_X_pow _),size,natDegree_X_pow]
    omega
  · intro a ha
    rw [eval_mul,vanishes a ha,zero_mul]

theorem solvable {P : F[X]} {y : F → F} (degree : P.natDegree < d)
    (few : (errors y P).card ≤ e) : ∃ E N, Solves y d e E N := by
  obtain ⟨E,m,sz,z⟩ := locator _ few
  refine ⟨E,E*P,m,sz,natDegree_mul_le.trans_lt (by omega),?_⟩
  intro a
  rw [eval_mul]
  by_cases h : y a = P.eval a
  · rw [h]
  · rw [z a (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩),zero_mul,zero_mul]

end CubicHP.Witness
