module

public import FccHP.GraphTapeLength

/-! A common polynomial in the original binary input length controls every materialized round. -/
@[expose] public section
namespace FccHP.GraphTape
open Iterate Materialize NPComplete.CookLevin
open Format (Data Field unary rows finite)
variable {N v m n t : ℕ}

structure Seed where
  n : ℕ
  initial : System n
  positive : 0 < n
  enough : n ≤ initial.tests

namespace Seed

variable (s : Seed) {i : ℕ}

def rounds := Nat.clog 2 s.initial.tests

def start := Orbit.clock s.rounds (encode s.initial)

def payload (t i : ℕ) := encode (s.initial.run t i)

theorem base : s.initial.size ≤ s.start.length := by
  rw [start,Orbit.clock_length]
  exact (header s.initial).trans (Nat.le_add_left _ _)

theorem intermediate (p : 0 < t) (h : i ≤ s.rounds) :
    (s.initial.run t i).size ≤ (2*s.start.length)^exponent t * s.start.length := by
  apply (run_size s.positive s.enough p i).2.trans
  apply Nat.mul_le_mul _ s.base
  have le : s.initial.tests ≤ s.start.length := (Nat.le_add_left _ _).trans s.base
  apply le_trans _ (Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 le) (exponent t))
  by_cases z : overhead t = 0
  · rw [z]
    cases i
    · rw [pow_zero]
      exact Nat.one_le_pow _ _ (by have := s.positive.trans_le s.enough; omega)
    simp
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero z) h).trans
    (bound_growth _ _ (s.positive.trans_le s.enough))

open Polynomial

noncomputable def space (t : ℕ) :=
  let m := (C 2 * X)^exponent t * X
  C 3 * m * m + C 275 * m + C 3

theorem fits (p : 0 < t) (h : i ≤ s.rounds) :
    (s.payload t i).length ≤ (space t).eval s.start.length := by
  have e := s.intermediate p h
  simp only [space,eval_add,eval_mul,eval_C,eval_pow,eval_X]
  exact (length _ (run_size s.positive s.enough p i).1).trans
    (Nat.add_le_add_right (Nat.add_le_add (Nat.mul_le_mul (Nat.mul_le_mul_left 3 e) e)
      (Nat.mul_le_mul_left 275 e)) 3)

end Seed
end FccHP.GraphTape
