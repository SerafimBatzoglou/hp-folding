module

public import CubicHP.CircuitProgram

/-! A satisfying assignment to the compiled system has the correct
    output on the new gate and satisfies the rest of the circuit. -/
@[expose] public section
namespace CubicHP.Amplify

open Clause Constraint
variable {n : ℕ}

namespace Plan
variable (g : Gate n) (P : Plan (n+1))

theorem test_out (i : Fin n) (y : Assignment n) :
    (result i).problem.accepts y ↔ y i = 1 := by
  constructor
  · exact fun h => of_decide_eq_true (h ⟨0,by exact Nat.one_pos⟩)
  · exact fun h _ => decide_eq_true h

theorem prepend_ok (y : P.problem.State) :
    (prepend g P).problem.accepts y ↔
      g.eval ((prepend g P).values y) = P.values y 0 ∧ P.problem.accepts y := by
  constructor
  · intro ok
    have a := ok (0 : Fin (P.problem.rows+1))
    refine ⟨?_,fun i => ?_⟩
    · exact of_decide_eq_true a
    · exact ok i.succ
  · rintro ⟨eq,b⟩ j
    cases j using Fin.cases with
    | zero => exact decide_eq_true eq
    | succ j => exact b j

theorem push {y : P.problem.State} {x : Assignment n}
    (e : P.values y = Fin.cons (g.eval x) x) :
    (prepend g P).values y = x := by
  funext i
  exact (congrFun e i.succ).trans (Fin.cons_succ ..)

theorem read_gate (y : P.problem.State)
    (ok : (prepend g P).problem.accepts y) :
    Fin.cons (g.eval ((prepend g P).values y)) ((prepend g P).values y) = P.values y := by
  funext i
  cases i using Fin.cases with
  | zero => exact ((prepend_ok g P y).mp ok).1
  | succ i => exact Fin.cons_succ ..

end Plan

end CubicHP.Amplify
