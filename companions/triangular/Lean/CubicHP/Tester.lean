module

public import CubicHP.TestReduction
import Mathlib.Tactic.Ring.Basic

/-! Isolate the assignment tester and the correction radius as
    separate hypotheses. Soundness is needed only on a satisfiable test. -/
@[expose] public section
namespace CubicHP.Constraint
open Clause

def distance {n : ℕ} (x y : Assignment n) :=
  (Finset.univ.filter (fun i => x i ≠ y i)).card

structure Codec (d t : ℕ) where
  encode : Assignment d → Assignment t
  decode : Assignment t → Assignment d
  correct : ∀ x y, 32*distance y (encode x) < t → decode y = x

structure Tester {l m k t : ℕ} (T : Tests l m k) (inputs : Fin t → Fin m)
    (accept : Assignment t → Prop) (R : ℕ) : Prop where
  positive : 0 < l
  designated : Function.Injective inputs
  complete : ∀ x, accept x → ∃ y, y ∘ inputs = x ∧ ∀ j, T.accepts j (read T y j) = true
  sound : (∃ x, accept x) → ∀ y, ∃ x, accept x ∧
    l*distance (y ∘ inputs) x ≤ R*(violations T y).card*t

theorem near {l R n t d : ℕ} (h : l*d ≤ R*n*t) (few : (32*R)*n < l) (pos : 0 < t) :
    32*d < t := by
  apply Nat.lt_of_mul_lt_mul_left (a := l)
  calc
    l*(32*d) = 32*(l*d) := by ring
    _ ≤ 32*(R*n*t) := Nat.mul_le_mul_left _ h
    _ = (32*R)*n*t := by ring
    _ < l*t := Nat.mul_lt_mul_of_pos_right few pos

end CubicHP.Constraint
