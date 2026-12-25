module

public import FccHP.TapePowers

/-! Generate the explicit modulus by the pair recurrence in executable list arithmetic. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

def pair (K : Type) [Field K] : ℕ → List K × List K
  | 0 => ([0,1],[1])
  | n+1 =>
    let (x,y) := pair K n
    (sum (product x x) (product y y), product x y)

def modulus (c : K) (n : ℕ) := sum (pair K n).1 (scale c (pair K n).2)

theorem pair_ok (K : Type) [Field K] (n : ℕ) :
    poly (pair K n).1 = (Tower.pair K n).1 ∧ poly (pair K n).2 = (Tower.pair K n).2 := by
  induction n with
  | zero => simp [pair,poly,Tower.pair]
  | succ n ih =>
    simp only [pair,Tower.pair,poly_sum,poly_mul,ih.1,ih.2,sq,and_self]

theorem modulus_eq (c : K) (n : ℕ) : poly (modulus c n) = Tower.modulus c n := by
  simp only [modulus,Tower.modulus,poly_sum,poly_scale,(pair_ok K n).1,(pair_ok K n).2]

def calcTuple {q : ℕ} (b : List K) (k : ℕ) (number : Fin q ≃ K)
    (x : Seven.Bits n × Fin q) :=
  (number x.2, fun i : Fin k => value (number x.2) (reps b x.1 i.val))

theorem tuple_eq {q k : ℕ} {P : K[X]}
    (hb : poly b = P) (m : P.Monic) (d : P.natDegree = n) (p : 0 < n)
    (number : Fin q ≃ K) (x : Seven.Bits n × Fin q) :
    calcTuple b k number x = tuple P k number x := by
  simp only [calcTuple,eval_value,reps_eq hb m d p,tuple,evaluate]
end FccHP.Tape
