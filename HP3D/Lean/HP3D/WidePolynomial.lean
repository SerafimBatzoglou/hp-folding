module

public import HP3D.WideTensor

/-! Soundness of a packed sign test for a sum of weighted products of three signed linear forms. -/
@[expose] public section
namespace HP3D.Wide
open Finset

namespace Tensor

abbrev Form := ℕ → ℤ
abbrev Triple := Form × Form × Form
abbrev Table := List (Triple × ℤ)

def store (k n : ℕ) (a : Triple) : Block :=
  combine (combine (stack k 1 a.1 n) (stack k (1*n) a.2.1 n))
    (stack k (1*(n*n)) a.2.2 n)

def coeff (n : ℕ) (a : Triple) := cross (n*n) (cross n a.1 a.2.1) a.2.2

theorem represents (k n : ℕ) (a : Triple) :
    Represents k (n*n*n) (store k n a) (coeff n a) :=
  ((Good.mul (stacked k 1 a.1 n) (stacked k (1*n) a.2.1 n)).mul
    (stacked k (1*(n*n)) a.2.2 n)).first

def test (k n : ℕ) (t : Table) := (dot (store k n) t).check k (n*n*n)

noncomputable section

def value (n : ℕ) (z : ℕ → ℝ) (a : Form) :=
  ∑ i ∈ range n, z i * (a i : ℝ)

def monomial (n : ℕ) (z : ℕ → ℝ) (a : Triple) :=
  value n z a.1 * value n z a.2.1 * value n z a.2.2

def polynomial (n : ℕ) (z : ℕ → ℝ) (t : Table) :=
  (t.map fun r => (r.2 : ℝ) * monomial n z r.1).sum

theorem distribute (n m : ℕ) (x y : ℕ → ℝ) (a b : Form) :
    value (n*m) (cross n x y) (cross n a b) = value n x a * value m y b := by
  rw [value,value,value,blocks,mul_sum]
  apply sum_congr rfl
  intro j _
  rw [sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [at_pair _ _ (mem_range.mp hi),at_pair _ _ (mem_range.mp hi),Int.cast_mul]
  ring

theorem expansion (n : ℕ) (z : ℕ → ℝ) (t : Table) :
    polynomial n z t =
      value (n*n*n) (cross (n*n) (cross n z z) z) (linear (coeff n) t) := by
  induction t with
  | nil => simp [polynomial,value,linear]
  | cons r t ih =>
    obtain ⟨a,c⟩ := r
    change (c:ℝ)*monomial n z a + polynomial n z t = _
    have e : monomial n z a =
        value (n*n*n) (cross (n*n) (cross n z z) z) (coeff n a) := by
      rw [monomial,coeff,distribute,distribute]
    rw [ih,e]
    simp only [value,linear,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,mul_sum,
      mul_add,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem sound {k n : ℕ} {t : Table} (pass : test k n t) {z : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ z i) : 0 ≤ polynomial n z t := by
  have a := dot_test (represents k n) pass
  rw [expansion,value]
  apply sum_nonneg
  intro i hi
  apply mul_nonneg
  · unfold cross
    exact mul_nonneg (mul_nonneg (nn _) (nn _)) (nn _)
  exact_mod_cast (a i (mem_range.mp hi))

end
end Tensor

end HP3D.Wide
