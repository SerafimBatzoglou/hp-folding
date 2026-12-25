module

public import HP3D.CompactPatternResidual

/-! Pool all pattern prices using the same decomposition for the linear and quadratic terms. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def perRun (k : ℕ) (a : ℕ → ℝ) (b e : Offers) (r : Fin 67) (i : ℕ) :=
  e r i + contract k a (b r)

theorem price_sum {k : ℕ} {p z : ℕ → ℝ} {α : Fin 67 → ℝ} (w : Decomposition z α)
    {T d L H : Kernel} {b e : Offers}
    (pos : ∀ i < 10, 0 ≤ p i) (total : ∑ i ∈ range 10, p i = 1)
    (l : Individual k T d L e) (q : PairBound k T H b) :
    (∑ i ∈ range 10, p i * (contract k (average T (dev z)) (directional d L i) +
      ∑ r, α r*perRun k (average T (dev z)) b e r i)) ≤
      linearPart p (dev z) L + cross 15 H (dev z) (dev z) := by
  have h := sum_le_sum (s:=range 10) fun i hi =>
    mul_le_mul_of_nonneg_left (individual w l i (mem_range.mp hi)) (pos i (mem_range.mp hi))
  have u := add_le_add h (pairs w q)
  let X := ∑ r, α r*contract k (average T (dev z)) (b r)
  have sub (i : ℕ) :
      ∑ r, α r*perRun k (average T (dev z)) b e r i = (∑ r, α r*e r i)+X := by
    simp only [X,perRun,mul_add,sum_add_distrib]
  simp only [sub,← add_assoc]
  simp only [mul_add,sum_add_distrib] at u ⊢
  rw [← sum_mul (s:=range 10) (f:=p) (a:=X),total,one_mul]
  exact u

end Pattern
end
end HP3D.Profile.Compact
