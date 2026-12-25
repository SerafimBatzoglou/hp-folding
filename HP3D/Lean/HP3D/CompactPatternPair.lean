module

public import HP3D.CompactScanSmall

/-! Sum the two oriented prices of every pair over the full 67-pattern decomposition. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
abbrev Prices := Fin 67 → ℕ → ℝ

def average (T : Kernel) (x : ℕ → ℝ) (a : ℕ) := contract 15 x (T a)

variable {z : ℕ → ℝ} {α : Fin 67 → ℝ}

theorem weighted (w : Decomposition z α) (T : Kernel) (k : ℕ) (f : ℕ → ℝ) :
    ∑ r, α r*contract k (average T (pattern r)) f =
      contract k (average T (dev z)) f :=
  mix f (fun i _ => mix (T i) w.deviations)

theorem swap (α : Fin 67 → ℝ) (u : Fin 67 → Fin 67 → ℝ) :
    ∑ i, α i * ∑ j, α j*u j i = ∑ i, α i * ∑ j, α j*u i j := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring

def PairBound (k : ℕ) (T H : Kernel) (b : Prices) :=
  ∀ i j, contract k (average T (pattern j)) (b i)+contract k (average T (pattern i)) (b j)
    ≤ cross 15 H (pattern i) (pattern j)+cross 15 H (pattern j) (pattern i)

theorem pairs {k : ℕ} {T H : Kernel} {b : Prices}
    (w : Decomposition z α) (e : PairBound k T H b) :
    ∑ i, α i*contract k (average T (dev z)) (b i) ≤ cross 15 H (dev z) (dev z) := by
  let B i j := contract k (average T (pattern j)) (b i)
  let C i j := cross 15 H (pattern i) (pattern j)
  have h : (∑ i, α i * ∑ j, α j*(B i j+B j i)) ≤
      ∑ i, α i * ∑ j, α j*(C i j+C j i) := by
    exact sum_le_sum fun i _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (e i j) (w.nonneg j)) (w.nonneg i)
  simp only [mul_add,sum_add_distrib] at h
  rw [swap α B,swap α C] at h
  have u : (∑ i, α i * ∑ j, α j*B i j) ≤ ∑ i, α i * ∑ j, α j*C i j := by linarith only [h]
  unfold B C at u
  simp only [weighted w, cross_mix H w.deviations] at u
  exact u

end Pattern
end
end HP3D.Profile.Compact
