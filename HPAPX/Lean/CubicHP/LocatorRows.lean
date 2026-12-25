module

public import CubicHP.PolynomialBits
import Mathlib.Tactic.Ring.Basic

/-! Write N(a) = E(a)y(a) as a linear system. The first d+e
    columns give N, and the last e give the lower coefficients of E. -/
@[expose] public section
namespace CubicHP.Witness
open Polynomial Clause Constraint

abbrev Col (d e : ℕ) := Fin (d+e) ⊕ Fin e
variable {F : Type} [Field F] [DecidableEq F] {d e : ℕ}

def rowAt (d e : ℕ) (y : F → F) (a : F) : Linear.Row (Col d e) F where
  a := Sum.elim (fun i => a^i.val) (fun i => -(y a * a^i.val))
  b := a^e*y a

def num (x : Col d e → F) (i : Fin (d+e)) := x (.inl i)
def loc (x : Col d e → F) (i : Fin e) := x (.inr i)

theorem row_ok (y : F → F) (a : F) (x : Col d e → F) :
    Linear.Holds (rowAt d e y a) x ↔
      (ofFn (d+e) (num x)).eval a = (leading (loc x)).eval a*y a := by
  have value : Linear.value (rowAt d e y a) x =
      evaluate (num x) a - y a * evaluate (loc x) a := by
    rw [Linear.value,Fintype.sum_sum_type,evaluate,evaluate,Finset.mul_sum,sub_eq_add_neg,
      ← Finset.sum_neg_distrib]
    apply congrArg₂ (· + ·) rfl
    apply Finset.sum_congr rfl
    intro i _
    change -(y a*a^i.val)*x (.inr i) = -(y a*(a^i.val*x (.inr i)))
    rw [neg_mul,mul_assoc]
  rw [Linear.Holds,value,evaluate_eq,evaluate_eq,sub_eq_iff_eq_add,leading,eval_add,
    eval_pow,eval_X]
  change _ = a^e*y a + _ ↔ _
  rw [add_mul,mul_comm (y a) ((ofFn e (loc x)).eval a)]

noncomputable def coords (d e : ℕ) (E N : F[X]) : Col d e → F :=
  Sum.elim (toFn (d+e) N) (toFn e E)

theorem row_solvable {E N : F[X]} {y : F → F} (h : Solves y d e E N) (a : F) :
    Linear.Holds (rowAt d e y a) (coords d e E N) := by
  rw [row_ok]
  change (ofFn _ (toFn (d+e) N)).eval a = (leading (toFn e E)).eval a*y a
  rw [leading_eq h.monic h.degree,ofFn_comp_toFn_eq_id_of_natDegree_lt h.small]
  exact h.fits a

end CubicHP.Witness
