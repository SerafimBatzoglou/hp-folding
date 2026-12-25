module

public import HP3D.CompactVectorColumns
public import HP3D.CompactPairedC

/-! Combine column tests with the two small tensors using the same support multipliers. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Vector
open HP3D.Wide


open HP3D.Wide.Tensor

variable {n m t c s : ℕ} {x y z : ℕ → ℝ} {f a b : ℕ → Form}

theorem combine_costs {u : List Use} {v : ℕ → ℝ} (ok : inRange t u)
    (valid : ∀ i, 0 ≤ Tensor.value n x (f i))
    (supports : ∀ i < t, 0 ≤ Tensor.value n x (a i) + Tensor.value m y (b i) + s*v i) :
    polynomial n x (fees c f a u) + Mixed.polynomial n m x y (fees c f b u) +
      bill n (c*s) x f u v ≤ 0 := by
  induction u with
  | nil => simp [fees,polynomial,Mixed.polynomial,bill]
  | cons r u ih =>
    rw [inRange,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at ok
    have h := ih ok.2
    have q := mul_nonneg (Nat.cast_nonneg (α:=ℝ) c)
      (mul_nonneg (mul_nonneg (valid r.2.1) (valid r.2.2)) (supports r.1 ok.1))
    simp only [fees,polynomial,Mixed.polynomial,bill,List.map_cons,List.sum_cons,
      monomial,Mixed.monomial,Int.cast_neg,Int.cast_natCast,Nat.cast_mul] at h ⊢
    linarith only [h,q]

theorem joint {d e r : Matrix} (hs : 0 ≤ (s:ℝ))
    (good : ∀ i < t, 0 ≤ amount z i (d++r))
    (graph : ∀ l ∈ labels d, Tensor.value n x (a l) + Tensor.value m y (b l) = (s:ℝ)*z l)
    (pos : positive t e)
    (offers : ∀ l ∈ labels e, 0 ≤ Tensor.value n x (a l) + Tensor.value m y (b l)) :
    ∀ i < t, 0 ≤ Tensor.value n x (rent a d e i) + Tensor.value m y (rent b d e i) +
      (s:ℝ)*extra z r i := by
  intro i hi
  have h := mul_nonneg hs (good i hi)
  rw [join,mul_add,← mapped i graph] at h
  have w := give pos offers hi
  simp only [Tensor.value,rent,Int.cast_add,mul_add,sum_add_distrib,extra] at h w ⊢
  linarith only [h,w]

theorem transfer {k j l : ℕ} {p : Table} {u : List Use} {g : ℕ → Table} {r : Matrix}
    {d : List Deduction} {q : List Square}
    (ok : inRange t u)
    (main : squared k n (p ++ fees c f a u) f d q)
    (aux : Mixed.certify j n m (fees c f b u))
    (cols : each l n (c*s) f u g r)
    (nn : ∀ i, 0 ≤ x i) (ny : ∀ i, 0 ≤ y i) (pos : ∀ i, 0 ≤ z i)
    (valid : ∀ i, 0 ≤ Tensor.value n x (f i))
    (supports : ∀ i < t, 0 ≤ Tensor.value n x (a i) + Tensor.value m y (b i) +
      (s:ℝ)*extra z r i) :
    0 ≤ polynomial n x p + part n x z g r := by
  have h := square_bound main nn valid
  have e := Mixed.verified aux nn ny
  have w := portions cols nn pos
  have v := combine_costs (c:=c) ok valid supports
  rw [poly_append] at h
  linarith only [h,e,w,v]

end Vector

end
end HP3D.Profile.Compact
