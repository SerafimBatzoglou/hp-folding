module

public import HP3D.WideSquares

/-! Check products of two forms in the scan coordinates and one form on the auxiliary flow counts. -/
@[expose] public section
namespace HP3D.Wide.Tensor
open Finset

namespace Mixed

def store (k n m : ℕ) (a : Triple) : Block :=
  combine (combine (stack k 1 a.1 n) (stack k (1*n) a.2.1 n))
    (stack k (1*(n*n)) a.2.2 m)

theorem represents (k n m : ℕ) (a : Triple) :
    Represents k (n*n*m) (store k n m a) (coeff n a) :=
  ((Good.mul (stacked k 1 a.1 n) (stacked k (1*n) a.2.1 n)).mul
    (stacked k (1*(n*n)) a.2.2 m)).first

def test (k n m : ℕ) (t : Table) := (dot (store k n m) t).check k (n*n*m)

noncomputable section

def monomial (n m : ℕ) (z y : ℕ → ℝ) (a : Triple) :=
  value n z a.1 * value n z a.2.1 * value m y a.2.2

def polynomial (n m : ℕ) (z y : ℕ → ℝ) (t : Table) :=
  (t.map fun r => (r.2 : ℝ) * monomial n m z y r.1).sum

theorem expansion (n m : ℕ) (z y : ℕ → ℝ) (t : Table) :
    polynomial n m z y t =
      value (n*n*m) (cross (n*n) (cross n z z) y) (linear (coeff n) t) := by
  induction t with
  | nil => simp [polynomial,value,linear]
  | cons r t ih =>
    obtain ⟨a,c⟩ := r
    change (c:ℝ)*monomial n m z y a + polynomial n m z y t = _
    have e : monomial n m z y a =
        value (n*n*m) (cross (n*n) (cross n z z) y) (coeff n a) := by
      rw [monomial,coeff,distribute,distribute]
    rw [ih,e]
    simp only [value,linear,List.map_cons,List.sum_cons,Int.cast_add,Int.cast_mul,mul_sum,
      mul_add,sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    ring

theorem sound {k n m : ℕ} {t : Table} (pass : test k n m t) {z y : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ z i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ polynomial n m z y t := by
  have a := dot_test (represents k n m) pass
  rw [expansion,value]
  apply sum_nonneg
  intro i hi
  apply mul_nonneg
  · unfold cross
    exact mul_nonneg (mul_nonneg (nn _) (nn _)) (hy _)
  exact_mod_cast (a i (mem_range.mp hi))


def orbit (r : Triple × ℤ) : Table :=
  let ((a,b,c),d) := r
  [((a,b,c),d),((b,a,c),d)]

def certify (k n m : ℕ) (t : Table) := test k n m (t.flatMap orbit)

theorem append (n m : ℕ) (z y : ℕ → ℝ) (t s : Table) :
    polynomial n m z y (t++s) = polynomial n m z y t + polynomial n m z y s := by
  simp [polynomial]

theorem symmetric (n m : ℕ) (z y : ℕ → ℝ) (t : Table) :
    polynomial n m z y (t.flatMap orbit) = 2 * polynomial n m z y t := by
  induction t with
  | nil => simp [polynomial]
  | cons r t ih =>
    rw [List.flatMap_cons,append,ih]
    obtain ⟨⟨a,b,c⟩,d⟩ := r
    simp only [polynomial,orbit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,monomial]
    ring

theorem verified {k n m : ℕ} {t : Table} (pass : certify k n m t) {z y : ℕ → ℝ}
    (nn : ∀ i, 0 ≤ z i) (hy : ∀ i, 0 ≤ y i) : 0 ≤ polynomial n m z y t := by
  have a := sound pass nn hy
  rw [symmetric] at a
  linarith only [a]

end
end Mixed

end HP3D.Wide.Tensor
