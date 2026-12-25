module

public import FccHP.TowerFraction

/-! One quadratic extension splits the next polynomial into the two conjugate polynomials of the preceding degree. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

open Polynomial
noncomputable section

variable {E : Type} [Field E]

theorem maps (f : K →+* E) (n : ℕ) :
    (pair K n).1.map f = (pair E n).1 ∧ (pair K n).2.map f = (pair E n).2 := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    simp only [pair,Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,ih.1,ih.2,and_self]

theorem split_eq (f : K →+* E) (x y : E) (add : x+y = f c) (mul : x*y = 1) (n : ℕ) :
    (modulus c (n+1)).map f = modulus x n * modulus y n := by
  have a : C x + C y = C (f c) := by rw [← map_add,add]
  have b : C x * C y = (1:E[X]) := by rw [← map_mul,mul,map_one]
  rw [modulus,pair]
  simp only [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_pow,map_C,
    (maps f n).1,(maps f n).2]
  unfold modulus
  linear_combination -((pair E n).1 * (pair E n).2)*a - ((pair E n).2)^2*b

theorem outside (c : K) (n : ℕ) [Fact (∀ r, r^2 ≠ 1+c*r)] (f : K[X]) :
    f.map (algebraMap K (Next c)) ≠ modulus (generator c) n := by
  intro eq
  have hm := (sizes K n).2.1
  have one := hm.coeff_natDegree
  have z := congrArg (fun p : (Next c)[X] => p.coeff (pair K n).2.natDegree) eq
  rw [modulus,← (maps (algebraMap K (Next c)) n).1,← (maps (algebraMap K (Next c)) n).2] at z
  simp only [coeff_map,coeff_add,coeff_C_mul,one,map_one,mul_one] at z
  have im := congrArg QuadraticAlgebra.im z
  simp [generator] at im
end

end FccHP.Tower
