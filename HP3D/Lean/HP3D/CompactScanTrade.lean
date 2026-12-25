module

public import HP3D.CompactScanTriangle

/-! One graph and one family of pattern inequalities per pair, using the same weights in every pair. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def contract (n : ℕ) (x f : ℕ → ℝ) := ∑ k ∈ range n, x k*f k

variable {d m n : ℕ} {z : ℕ → ℝ} {α : Fin m → ℝ}

theorem resource {J : ℕ → ℝ} {R : Fin m → ℕ → ℝ}
    (a : ∀ k < d, ∑ i, α i*R i k ≤ J k) {γ : ℕ → ℝ}
    (g : ∀ k < d, 0 ≤ γ k) :
    ∑ i, α i*contract d (R i) γ ≤ contract d J γ := by
  unfold contract
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro k hk
  have l := mem_range.mp hk
  apply le_trans _ (mul_le_mul_of_nonneg_right (a k l) (g k l))
  rw [sum_mul]
  exact sum_le_sum fun i _ => (mul_assoc ..).symm.le

def corrections (α : Fin m → ℝ) (K : Fin m → Kernel) : Kernel :=
  fun i j => ∑ r, α r*K r i j

theorem combine_price {x y : ℕ → ℝ} {r J : Fin m → ℕ → ℝ}
    (pos : ∀ i, 0 ≤ α i)
    (e : ∀ k < 15, ∑ i, α i*r i k = x k)
    (cap : ∀ k < d, ∑ i, α i*J i k ≤ y k)
    {c γ : ℕ → ℝ} (g : ∀ k < d, 0 ≤ γ k)
    {A D : ℝ} {K : Fin m → ℝ}
    (h : A ≤ D + contract 15 x c - contract d y γ)
    (t : ∀ i, contract 15 (r i) c - contract d (J i) γ ≤ K i) :
    A ≤ D + ∑ i, α i*K i := by
  have b : ∑ i, α i*contract 15 (r i) c = contract 15 x c := mix c e
  have f := resource cap g
  have s := sum_le_sum (s:=univ) fun i _ => mul_le_mul_of_nonneg_left (t i) (pos i)
  simp only [mul_sub,sum_sub_distrib,b] at s
  linarith only [s,h,f]

theorem capacity_price {α : Fin 67 → ℝ} (w : Decomposition z α)
    {c γ : ℕ → ℝ} (g : ∀ k < 7, 0 ≤ γ k)
    {A D : ℝ} {K : Fin 67 → ℝ}
    (h : A ≤ D + contract 15 (dev z) c - contract 7 (supply z) γ)
    (t : ∀ i, contract 15 (pattern i) c - contract 7 (fun k => pattern i (15+k)) γ ≤ K i) :
    A ≤ D + ∑ i, α i*K i :=
  combine_price (r:=pattern) (J:=fun i k => pattern i (15+k)) (x:=dev z) (y:=supply z)
    w.nonneg w.deviations w.capacity g h t

theorem vertex_price {α : Fin 66 → ℝ} (w : VertexWeights z α)
    {c : ℕ → ℝ} {A D : ℝ} {K : Fin 66 → ℝ}
    (h : A ≤ D + contract 15 (dev z) c)
    (t : ∀ i, contract 15 (vertex i) c ≤ K i) :
    A ≤ D + ∑ i, α i*K i := by
  apply le_trans h
  apply add_le_add le_rfl
  unfold contract at *
  rw [← mix c w.deviations]
  exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (t i) (w.nonneg i)

theorem final_comparison {p : ℕ → ℝ} (a : ∀ i < n, 0 ≤ p i)
    {C score : ℝ} {A D : Kernel} {K : Fin m → Kernel}
    (cubic : 0 ≤ C + triangle n p A)
    (row : ∀ i < n, ∀ j < n, i ≤ j → A i j ≤ D i j + ∑ r, α r*K r i j)
    (lower : C + triangle n p D + triangle n p (corrections α K) ≤ score) :
    0 ≤ score := by
  have b := triangle_mono a (D:=A) (P:=fun i j => D i j+corrections α K i j) row
  rw [triangle_add] at b
  linarith only [cubic,b,lower]

end Scan

end
end HP3D.Profile.Compact
