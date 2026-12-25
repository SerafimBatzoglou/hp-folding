module

public import HP3D.CompactScanTrade

/-! Share one set of weights between all 55 or 66 pairs in the vertex price proof. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def truncate (B : Kernel) : Kernel := fun i j => if i < 10 ∧ j < 10 then B i j else 0

theorem truncated {n : ℕ} (a : 10 ≤ n) (p : ℕ → ℝ) (B : Kernel) :
    cross n (truncate B) p p = cross 10 B p p := by
  have h : range 10 ⊆ range n := range_mono a
  unfold cross
  have w : ∀ i ∈ range n, i ∉ range 10 →
      p i * (∑ j ∈ range n, p j * truncate B i j) = 0 := by
    intro i _ f
    have d : ¬ i < 10 := fun t => f (mem_range.mpr t)
    simp [truncate,d]
  rw [← sum_subset h w]
  apply sum_congr rfl
  intro i hi
  apply congrArg (p i * ·)
  have u : ∀ j ∈ range n, j ∉ range 10 → p j * truncate B i j = 0 := by
    intro j _ f
    have d : ¬ j < 10 := fun t => f (mem_range.mpr t)
    simp [truncate,d]
  rw [← sum_subset h u]
  exact sum_congr rfl fun j hj => by simp [truncate,mem_range.mp hi,mem_range.mp hj]

theorem distribute {m : ℕ} (α : Fin m → ℝ) (W : Fin m → Kernel) :
    corrections α (fun r => foldPair (truncate (W r))) =
      foldPair (truncate (corrections α W)) := by
  funext i j
  by_cases t : i = j
  · simp [t,corrections,foldPair,truncate]
  by_cases a : i < 10 <;> by_cases b : j < 10 <;>
    simp [corrections,foldPair,truncate,t,a,b,mul_add,sum_add_distrib]

theorem fold_correction {m n : ℕ} (hn : 10 ≤ n) (α : Fin m → ℝ) (p : ℕ → ℝ)
    (W : Fin m → Kernel) :
    triangle n p (corrections α (fun r => foldPair (truncate (W r)))) =
      ∑ i ∈ range 10, p i * ∑ r, α r*contract 10 p (W r i) := by
  rw [distribute,triangle_fold,truncated hn]
  unfold cross corrections contract
  apply sum_congr rfl
  intro i _
  apply congrArg (p i * ·)
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun r _ => sum_congr rfl fun j _ => by ring

def augmented (b : Fin 66 → Kernel) (η : ℝ) (g : Fin 66 → ℝ) (r : Fin 66) : Kernel :=
  fun i j => b r i j+η*g r

def vertexCharge (b : Fin 66 → Kernel) (η : ℝ) (g : Fin 66 → ℝ) (r : Fin 66) : Kernel :=
  foldPair (truncate (augmented b η g r))

theorem split_charge {n : ℕ} (hn : 10 ≤ n) (β : Fin 66 → ℝ) (p : ℕ → ℝ)
    (total : ∑ i ∈ range 10, p i = 1) (b : Fin 66 → Kernel) (η : ℝ) (g : Fin 66 → ℝ) :
    triangle n p (corrections β (vertexCharge b η g)) =
      (∑ i ∈ range 10, p i * ∑ r, β r*contract 10 p (b r i)) + ∑ r, β r * (η*g r) := by
  have a (i : ℕ) (r : Fin 66) :
      contract 10 p (augmented b η g r i) = contract 10 p (b r i)+η*g r := by
    simp only [contract,augmented,mul_add,sum_add_distrib]
    rw [← sum_mul,total,one_mul]
  rw [show vertexCharge b η g = fun r => foldPair (truncate (augmented b η g r)) by rfl,
    fold_correction hn]
  simp only [a,mul_add,sum_add_distrib]
  rw [← sum_mul (s:=range 10) (f:=p) (a:=∑ r, β r*(η*g r)),total,one_mul]

end Scan

end
end HP3D.Profile.Compact
