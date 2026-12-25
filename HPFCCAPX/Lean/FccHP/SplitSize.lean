module

public import FccHP.SplitRecovery

/-! A quartic word bound in the original clause count. All constants
depend only on the degree, number of thresholds and scale. -/
@[expose] public section
namespace FccHP.Clause.Split
variable {v l D : ℕ} {F : Formula v l} {x y : Occ l}
  {W : Wiring l D} {a : Fin v → Bool} {u : Occ l → Bool}

open Coding Graded Seven Tripartite
variable {J K r : ℕ} {vars len : Fin J → ℕ}
  {A : ∀ i, Formula (vars i) (len i)} {R : ∀ i, Wiring (len i) D}

def lengths (D : ℕ) (len : Fin J → ℕ) (i : Fin J) := count D (len i)

theorem sizes_sum (D : ℕ) (len : Fin J → ℕ) :
    ∑ i, sizes (lengths D len) i = (6651*(1+6*D))*(∑ i, len i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold sizes Torus.sizeAt Torus.count parts triples lengths count
  ring

theorem names_sum (D : ℕ) (len : Fin J → ℕ) :
    ∑ i, names (lengths D len) i = (8748*(1+6*D))*(∑ i, len i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  unfold names Torus.namesAt Torus.labels parts triples lengths count
  ring

def factor (J D r : ℕ) :=
  (2^(2*r) + weightDen r J * (6651*(1+6*D)) + 1) * (8748*(1+6*D)+5)

theorem quadratic (a b c x : ℕ) :
    (a + b*x + 1)*(c*x) + 4*(a+b*x) + 1 ≤ (a+b+1)*(c+5)*(x+1)^2 := by
  have p : a+b*x+1 ≤ (a+b+1)*(x+1) := by
    rw [Nat.mul_add, Nat.mul_one,Nat.add_mul,Nat.add_mul]
    omega
  have q : c*x+5 ≤ (c+5)*(x+1) := by
    rw [Nat.mul_add,Nat.mul_one,Nat.add_mul]
    omega
  calc
    _ ≤ (a+b*x+1)*(c*x+5) := by rw [Nat.mul_add _ (c*x) 5]; omega
    _ ≤ _ := (Nat.mul_le_mul p q).trans_eq (by ring)

theorem scale_bound (big : Large r) (hJ : 0 < J) (valid : ∀ i, 0 < len i) (D : ℕ) :
    population r (sizes (lengths D len)) (names (lengths D len)) +
      total r (sizes (lengths D len)) + 1 ≤ factor J D r * ((∑ i, len i)+1)^2 := by
  have hp (i) : 0 < sizes (lengths D len) i := by
    unfold sizes Torus.sizeAt Torus.count parts triples lengths count
    have := valid i
    positivity
  have t := Nat.add_le_add_right (Nat.add_le_add
    (population_poly big (sizes (lengths D len)) (names (lengths D len)))
    (total_linear big hp hJ)) 1
  rw [sizes_sum,names_sum,← Nat.mul_assoc (weightDen r J)] at t
  exact t.trans (quadratic _ _ _ _)

def coefficient (J D r : ℕ) := wordCoeff r * (factor J D r)^2

theorem word_bound (big : Large r) (hJ : 0 < J) (valid : ∀ i, 0 < len i) (D : ℕ) :
    wordCoeff r * (population r (sizes (lengths D len)) (names (lengths D len)) +
      total r (sizes (lengths D len)) + 1)^2 ≤ coefficient J D r * ((∑ i, len i)+1)^4 :=
  (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (scale_bound big hJ valid D) 2)).trans_eq
    (by unfold coefficient; ring)

end FccHP.Clause.Split
