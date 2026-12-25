module

public import FccHP.TowerStage

/-! Executable little-endian polynomial lists and their interpretation. -/
@[expose] public section
namespace FccHP.Tape
open Polynomial Coding
variable {K : Type} [Field K] {x : K} {a b : List K} {n : ℕ}

noncomputable def poly : List K → K[X]
  | [] => 0
  | x::xs => C x + poly xs * X

def value (x : K) : List K → K
  | [] => 0
  | a::as => a + value x as * x

def sum : List K → List K → List K
  | [],ys => ys
  | xs,[] => xs
  | x::xs,y::ys => (x+y)::sum xs ys

def scale (x : K) (xs : List K) := xs.map (x * ·)

def product (xs : List K) : List K → List K
  | [] => []
  | y::ys => sum (scale y xs) (0 :: product xs ys)

theorem eval_value (x : K) (a : List K) : value x a = (poly a).eval x := by
  induction a <;> simp [value,poly, *]

theorem poly_sum (a b : List K) : poly (sum a b) = poly a + poly b := by
  induction a generalizing b with
  | nil => simp [sum,poly]
  | cons x a ih =>
    cases b with
    | nil => simp [sum,poly]
    | cons y b =>
      rw [sum,poly,poly,poly,ih,map_add]
      ring

theorem poly_scale (x : K) (a : List K) : poly (scale x a) = C x * poly a := by
  induction a with
  | nil => simp [scale,poly]
  | cons y a ih =>
    change poly (x*y :: scale x a) = _
    rw [poly,poly,ih,map_mul]
    ring

theorem poly_mul (a b : List K) : poly (product a b) = poly a * poly b := by
  induction b with
  | nil => simp [product,poly]
  | cons y b ih =>
    rw [product,poly_sum,poly_scale,poly,poly,ih,map_zero]
    ring
end FccHP.Tape
