module

public import HP3D.WideSymmetric

/-! Subtract multiples of squares of arbitrary signed forms times certified nonnegative prices. -/
@[expose] public section
namespace HP3D.Wide.Tensor
open Finset

abbrev Square := ℕ × ℕ × Form

def charge (f : ℕ → Form) (s : Square) : Triple × ℤ :=
  ((s.2.2, s.2.2, f s.2.1), -(s.1:ℤ))

def squared (k n : ℕ) (p : Table) (f : ℕ → Form) (d : List Deduction) (s : List Square) :=
  certify k n (p ++ s.map (charge f)) f d

theorem square_cost {n : ℕ} {z : ℕ → ℝ} {f : ℕ → Form}
    (valid : ∀ i, 0 ≤ value n z (f i)) (s : List Square) :
    polynomial n z (s.map (charge f)) ≤ 0 := by
  induction s with
  | nil => simp [polynomial]
  | cons t s ih =>
    rw [List.map_cons]
    change (((charge f t).2:ℝ)*monomial n z (charge f t).1) +
      polynomial n z (s.map (charge f)) ≤ 0
    apply add_nonpos _ ih
    simp only [charge,Int.cast_neg,Int.cast_natCast,monomial]
    exact mul_nonpos_of_nonpos_of_nonneg (by simp)
      (mul_nonneg (mul_self_nonneg _) (valid _))

theorem square_bound {k n : ℕ} {p : Table} {f : ℕ → Form} {d : List Deduction} {s : List Square}
    (ok : squared k n p f d s) {z : ℕ → ℝ} (nn : ∀ i, 0 ≤ z i)
    (valid : ∀ i, 0 ≤ value n z (f i)) : 0 ≤ polynomial n z p := by
  have h := verified ok nn valid
  rw [poly_append] at h
  exact h.trans (add_le_of_nonpos_right (square_cost valid _))

end HP3D.Wide.Tensor
