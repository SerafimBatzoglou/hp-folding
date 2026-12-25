module

public import FccHP.TowerGround

/-! Numerator and denominator of the iterates of X + 1/X, without division. -/
@[expose] public section
namespace FccHP.Tower
open QuadraticAlgebra
variable {K : Type} [Field K] {c : K}

open Polynomial
noncomputable section

def pair (K : Type) [Field K] : ℕ → K[X] × K[X]
  | 0 => (X,1)
  | n+1 =>
    let (a,b) := pair K n
    (a^2+b^2,a*b)

def modulus (c : K) (n : ℕ) := (pair K n).1 + C c * (pair K n).2

theorem sizes (K : Type) [Field K] (n : ℕ) :
    (pair K n).1.Monic ∧ (pair K n).2.Monic ∧
    (pair K n).1.natDegree = 2^n ∧ (pair K n).2.natDegree+1 = 2^n := by
  induction n with
  | zero => simp [pair]
  | succ n ih =>
    obtain ⟨a,b,f,g⟩ := ih
    have h : ((pair K n).2 ^ 2).natDegree < ((pair K n).1 ^ 2).natDegree := by
      rw [natDegree_pow,natDegree_pow]
      omega
    rw [pair]
    refine ⟨(a.pow 2).add_of_left (degree_lt_degree h),a.mul b,?_,?_⟩
    · rw [natDegree_add_eq_left_of_natDegree_lt h,natDegree_pow,f,pow_succ,mul_comm]
    rw [natDegree_mul a.ne_zero b.ne_zero,pow_succ]
    omega

theorem degree_info (c : K) (n : ℕ) :
    (modulus c n).Monic ∧ (modulus c n).natDegree = 2^n := by
  obtain ⟨a,_,f,g⟩ := sizes K n
  have h : (C c * (pair K n).2).natDegree < (pair K n).1.natDegree := by
    apply lt_of_le_of_lt (natDegree_C_mul_le _ _)
    omega
  exact ⟨a.add_of_left (degree_lt_degree h),(natDegree_add_eq_left_of_natDegree_lt h).trans f⟩
end

end FccHP.Tower
