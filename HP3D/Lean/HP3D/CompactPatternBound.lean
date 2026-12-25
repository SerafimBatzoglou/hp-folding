module

public import HP3D.CompactPatternPrices

/-! Combine pair and individual prices, seven run constraints, and the common cubic test. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
/-- The pair coefficients represent the average-direction terms of L. -/
def Shifted (n m k : ℕ) (p q a : ℕ → ℝ) (d L D D' : Kernel) :=
  triangle n q D' = triangle m p D +
    ∑ i ∈ range 10, p i*contract k a (directional d L i)

/-- The same representation after including the payment b for one pattern. -/
def Paid (n k : ℕ) (p q a : ℕ → ℝ) (b e : Offers) (K : Fin 67 → Kernel) :=
  ∀ r, triangle n q (K r) = ∑ i ∈ range 10, p i*perRun k a b e r i

theorem pool (n : ℕ) (q : ℕ → ℝ) (α : Fin 67 → ℝ) (K : Fin 67 → Kernel) :
    triangle n q (corrections α K) = ∑ r, α r*triangle n q (K r) := by
  simp only [triangle,corrections,mul_sum]
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro i _
  rw [sum_comm (s:=univ)]
  apply sum_congr rfl
  intro j _
  split <;> simp [*,mul_left_comm]

structure Tests (m n k : ℕ) (p q z : ℕ → ℝ) (C : ℝ)
    (T d L H D D' A : Kernel) (b e : Offers) (K : Fin 67 → Kernel) (c γ : ℕ → Kernel) : Prop where
  pos : ∀ i < 10, 0 ≤ p i
  total : ∑ i ∈ range 10, p i = 1
  extra : ∀ i < n, 0 ≤ q i
  pair : PairBound k T H b
  one : Individual k T d L e
  base : Shifted n m k p q (average T (dev z)) d L D D'
  price : Paid n k p q (average T (dev z)) b e K
  sign : ∀ i < n, ∀ j < n, i ≤ j → ∀ t < 7, 0 ≤ γ i j t
  graph : ∀ i < n, ∀ j < n, i ≤ j →
    A i j ≤ D' i j + contract 15 (dev z) (c i j) - contract 7 (supply z) (γ i j)
  numeric : ∀ i < n, ∀ j < n, i ≤ j → ∀ r,
    contract 15 (pattern r) (c i j)-contract 7 (fun t => pattern r (15+t)) (γ i j) ≤ K r i j
  cubic : 0 ≤ C+triangle n q A

theorem lower {P : ArcId → ℝ} (f : Flow P)
    {m n k : ℕ} {p q : ℕ → ℝ} {C : ℝ} {T d L H D D' A : Kernel}
    {b e : Offers} {K : Fin 67 → Kernel} {c γ : ℕ → Kernel}
    (h : Tests m n k p q (col P) C T d L H D D' A b e K c γ) :
    0 ≤ estimate m p (dev (col P)) C D L H := by
  obtain ⟨α,w⟩ := decomposition f
  apply final_comparison (α:=α) (D:=D') (K:=K) h.extra h.cubic
  · intro i hi j hj o
    exact capacity_price w (h.sign i hi j hj o) (h.graph i hi j hj o) (h.numeric i hi j hj o)
  have u := price_sum w h.pos h.total h.one h.pair
  have A := h.base
  unfold Shifted at A
  have B := h.price
  unfold Paid at B
  have g : triangle n q (corrections α K) =
      ∑ i ∈ range 10, p i*∑ r, α r*perRun k (average T (dev (col P))) b e r i := by
    rw [pool]
    simp only [B,mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..
  rw [A,g]
  simp only [mul_add,sum_add_distrib] at u
  unfold estimate
  linarith only [u]

end Pattern
end
end HP3D.Profile.Compact
