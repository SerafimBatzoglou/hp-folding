module

public import HP3D.CompactPatternBound

/-! Shifted averages as linear forms on the common coordinates. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
def represent (axis : ℕ) (lo : ℝ) (a j : ℕ) : ℝ :=
  (if j < 10 ∧ a = axis then lo else 0) + if j = 10+a then 1/20 else 0

structure Coordinates (n k axis : ℕ) (lo : ℝ) (p q A : ℕ → ℝ) : Prop where
  size : 10+k ≤ n
  first : ∀ i < 10, q i = p i
  unit : ∑ i ∈ range 10, p i = 1
  high : ∀ a < k, q (10+a) = 20*(A a-if a = axis then lo else 0)

variable {n k axis : ℕ} {lo : ℝ} {p q A : ℕ → ℝ}

theorem Coordinates.total (c : Coordinates n k axis lo p q A) : ∑ i ∈ range 10, q i = 1 :=
  (sum_congr rfl fun i hi => c.first i (mem_range.mp hi)).trans c.unit

theorem Coordinates.original (c : Coordinates n k axis lo p q A) (a : ℕ) (h : a < k) :
    contract n q (represent axis lo a) = A a := by
  have n₀ := c.size
  have sub : range 10 ⊆ range n := range_mono (by omega)
  have eq : ∑ i ∈ range n, q i * (if i < 10 ∧ a = axis then lo else 0) =
      if a = axis then lo else 0 := by
    rw [← sum_subset sub (by
      intro i _ hi
      simp [show ¬ i < 10 from fun l => hi (mem_range.mpr l)])]
    by_cases t : a = axis
    · simp only [t,and_true,ite_true]
      rw [sum_congr rfl (fun i hi => congrArg (q i * ·)
        (ite_eq_left (mem_range.mp hi) : (if i < 10 then lo else 0) = lo)),← sum_mul,c.total,one_mul]
    simp [t]
  have t : 10+a ∈ range n := mem_range.mpr (by omega)
  simp only [contract,represent,mul_add,sum_add_distrib,eq]
  simp only [mul_ite,mul_zero,sum_ite_eq',ite_eq_left t,c.high a h]
  ring

def route (k axis : ℕ) (lo : ℝ) (v : ℕ → ℝ) (j : ℕ) :=
  contract k v (fun a => represent axis lo a j)

theorem Coordinates.route_eval (c : Coordinates n k axis lo p q A) (v : ℕ → ℝ) :
    contract n q (route k axis lo v) = contract k A v := by
  unfold contract route
  simp only [contract,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a ha
  rw [← c.original a (mem_range.mp ha),contract,sum_mul]
  exact sum_congr rfl fun j _ => by ring

end Pattern
end
end HP3D.Profile.Compact
