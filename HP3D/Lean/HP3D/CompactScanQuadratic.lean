module

public import HP3D.CompactScanSigned

/-! Combine the 231 matrix bounds with the 66 normalized directions and the match cap. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

abbrev Kernel := ℕ → ℕ → ℝ
def sym (H : Kernel) : Kernel := fun k l => (H k l+H l k)/2

theorem cross_sym (n : ℕ) (H : Kernel) (d : ℕ → ℝ) :
    cross n (sym H) d d = cross n H d d := by
  have b : (∑ i ∈ range n, ∑ j ∈ range n, d i*(d j*H j i)) = cross n H d d := by
    rw [sum_comm]
    simp only [cross,mul_sum]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
  unfold cross at *
  simp only [mul_sum] at b
  simp only [sym,mul_sum,mul_div_assoc',mul_add]
  simp only [div_eq_mul_inv,← sum_mul,sum_add_distrib]
  rw [b]
  ring

variable {m n : ℕ} {x : ℕ → ℝ} {R : Fin m → ℕ → ℝ} {w : Fin m → ℝ}

theorem mix (f : ℕ → ℝ) (e : ∀ k < n, ∑ i, w i*R i k = x k) :
    ∑ i, w i * (∑ k ∈ range n, R i k*f k) = ∑ k ∈ range n, x k*f k := by
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k hk => ?_
  rw [← e k (mem_range.mp hk),sum_mul]
  exact sum_congr rfl fun i _ => (mul_assoc ..).symm

theorem cross_mix (H : Kernel) (e : ∀ k < n, ∑ i, w i*R i k = x k) :
    ∑ i, w i * ∑ j, w j * cross n H (R i) (R j) = cross n H x x := by
  unfold cross
  rw [← mix (fun k => ∑ l ∈ range n, x l*H k l) e]
  apply sum_congr rfl
  intro i _
  apply congrArg (w i * ·)
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  rw [← e l (mem_range.mp hl),sum_mul,mul_sum]
  exact sum_congr rfl fun j _ => by ring

theorem vertex_term {z : ℕ → ℝ} {β : Fin 66 → ℝ} (t : VertexWeights z β)
    {η : ℝ} (u : z 4 ≤ η) (H G : Kernel) (g : Fin 66 → ℝ)
    (bound : ∀ k < 21, ∀ l < 21, G k l ≤ signedMatrix (sym H) k l)
    (neg : ∀ i, g i ≤ 0)
    (payments : ∀ i j, g i ≤ cross 21 G (positive i) (positive j)) :
    ∑ i, β i * (η*g i) ≤ cross 15 H (dev z) (dev z) := by
  rw [← cross_sym,← cross_mix (sym H) t.deviations]
  apply sum_le_sum
  intro i _
  apply mul_le_mul_of_nonneg_left _ (t.nonneg i)
  calc
    η*g i ≤ z 4*g i := mul_le_mul_of_nonpos_right u (neg i)
    _ = ∑ j, β j * g i := by rw [← t.total,sum_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro j _
      apply mul_le_mul_of_nonneg_left _ (t.nonneg j)
      rw [← cross_signed]
      apply (payments i j).trans
      apply sum_le_sum
      intro k hk
      apply mul_le_mul_of_nonneg_left _ (positive_nn i k)
      exact sum_le_sum fun l hl => mul_le_mul_of_nonneg_left
        (bound k (mem_range.mp hk) l (mem_range.mp hl)) (positive_nn j l)

end Scan

end
end HP3D.Profile.Compact
