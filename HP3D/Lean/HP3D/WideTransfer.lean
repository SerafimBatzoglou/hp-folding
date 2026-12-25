module

public import HP3D.WideMixed

/-! Combine the two coefficient tests using matched charges against the same nonnegative linear estimates. -/
@[expose] public section
namespace HP3D.Wide.Tensor
open Finset


abbrev Use := ℕ × ℕ × ℕ

def fees (c : ℕ) (f a : ℕ → Form) (l : List Use) : Table :=
  l.map fun r => ((f r.2.1,f r.2.2,a r.1),-(c:ℤ))

def inRange (t : ℕ) (l : List Use) := l.all fun r => decide (r.1 < t)

variable {n m t : ℕ} {f a b : ℕ → Form} {x y : ℕ → ℝ}

theorem balanced (c : ℕ) {l : List Use} (ok : inRange t l)
    (valid : ∀ i, 0 ≤ value n x (f i))
    (supports : ∀ i < t, 0 ≤ value n x (a i) + value m y (b i)) :
    polynomial n x (fees c f a l) + Mixed.polynomial n m x y (fees c f b l) ≤ 0 := by
  unfold inRange at ok
  induction l with
  | nil => simp [fees,polynomial,Mixed.polynomial]
  | cons r l ih =>
    rw [List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih ok.2
    have p := mul_nonneg (mul_nonneg (valid r.2.1) (valid r.2.2)) (supports r.1 ok.1)
    have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c) p
    simp only [fees,polynomial,Mixed.polynomial,List.map_cons,List.sum_cons,
      monomial,Mixed.monomial,Int.cast_neg,Int.cast_natCast] at h ⊢
    linarith only [h,q]

theorem transfer {k j c : ℕ} {p r : Table} {l : List Use}
    {d : List Deduction} {s : List Square} (ok : inRange t l)
    (pure : squared k n (p ++ fees c f a l) f d s)
    (aux : Mixed.certify j n m (r ++ fees c f b l))
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i)
    (valid : ∀ i, 0 ≤ value n x (f i))
    (supports : ∀ i < t, 0 ≤ value n x (a i) + value m y (b i)) :
    0 ≤ polynomial n x p + Mixed.polynomial n m x y r := by
  have u := square_bound pure nn valid
  have v := Mixed.verified aux nn ny
  have w := balanced c ok valid supports
  rw [poly_append] at u
  rw [Mixed.append] at v
  linarith only [u,v,w]

end HP3D.Wide.Tensor
