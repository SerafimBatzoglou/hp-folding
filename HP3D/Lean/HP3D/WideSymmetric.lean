module

public import HP3D.WidePolynomial

/-! Symmetrize each product to collect equal monomials. Subtract certified nonnegative products before testing coefficients. -/
@[expose] public section
namespace HP3D.Wide
open Finset

namespace Tensor

def orbit (r : Triple × ℤ) : Table :=
  let ((a,b,c),d) := r
  [((a,b,c),d),((a,c,b),d),((b,a,c),d),((b,c,a),d),((c,a,b),d),((c,b,a),d)]

abbrev Deduction := ℕ × ℕ × ℕ × ℕ

def deduct (f : ℕ → Form) (t : Deduction) : Triple × ℤ :=
  ((f t.2.1, f t.2.2.1, f t.2.2.2), -(t.1:ℤ))

def certify (k n : ℕ) (p : Table) (f : ℕ → Form) (d : List Deduction) :=
  test k n ((p ++ d.map (deduct f)).flatMap orbit)

noncomputable section

theorem poly_append (n : ℕ) (z : ℕ → ℝ) (a b : Table) :
    polynomial n z (a++b) = polynomial n z a + polynomial n z b := by
  simp [polynomial]

theorem symmetric (n : ℕ) (z : ℕ → ℝ) (p : Table) :
    polynomial n z (p.flatMap orbit) = 6 * polynomial n z p := by
  induction p with
  | nil => simp [polynomial]
  | cons r p ih =>
    rw [List.flatMap_cons,poly_append,ih]
    obtain ⟨⟨a,b,c⟩,d⟩ := r
    simp only [polynomial,orbit,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,monomial]
    ring

theorem verified {k n : ℕ} {p : Table} {f : ℕ → Form} {d : List Deduction}
    (ok : certify k n p f d) {z : ℕ → ℝ} (nn : ∀ i, 0 ≤ z i)
    (valid : ∀ i, 0 ≤ value n z (f i)) : 0 ≤ polynomial n z p := by
  have h := sound ok nn
  rw [symmetric,poly_append] at h
  have neg : polynomial n z (d.map (deduct f)) ≤ 0 := by
    clear ok h
    induction d with
    | nil => simp [polynomial]
    | cons t d ih =>
      rw [List.map_cons]
      change (((deduct f t).2:ℝ)*monomial n z (deduct f t).1) +
        polynomial n z (d.map (deduct f)) ≤ 0
      apply add_nonpos _ ih
      simp only [deduct,Int.cast_neg,Int.cast_natCast,monomial]
      exact mul_nonpos_of_nonpos_of_nonneg (by simp)
        (mul_nonneg (mul_nonneg (valid _) (valid _)) (valid _))
  linarith only [h,neg]

end
end Tensor

end HP3D.Wide
