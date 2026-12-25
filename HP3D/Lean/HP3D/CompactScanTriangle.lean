module

public import HP3D.CompactScanQuadratic

/-! Combine bounds on ordered products using one certificate per unordered pair. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

def triangle (n : ℕ) (p : ℕ → ℝ) (F : Kernel) :=
  ∑ i ∈ range n, ∑ j ∈ range n, if i ≤ j then p i*p j*F i j else 0

def foldPair (B : Kernel) : Kernel :=
  fun i j => B i j+(if i = j then 0 else B j i)

theorem triangle_fold (n : ℕ) (p : ℕ → ℝ) (B : Kernel) :
    triangle n p (foldPair B) = cross n B p p := by
  let d (i j : ℕ) := if i ≤ j then p i*p j*B i j else 0
  let u (i j : ℕ) := if j < i then p i*p j*B i j else 0
  have h (i j : ℕ) : (if i ≤ j then p i*p j*foldPair B i j else 0) = d i j+u j i := by
    unfold d u foldPair
    rcases lt_trichotomy i j with a|a|a
    · simp only [a.le,a.ne,a,ite_true,ite_false]
      ring
    · subst j
      simp
    simp [a.not_ge,a.not_gt]
  have b (i j : ℕ) : p i*(p j*B i j) = d i j+u i j := by
    unfold d u
    rcases le_or_gt i j with a|a
    · simp [a,a.not_gt,mul_assoc]
    simp [a,a.not_ge,mul_assoc]
  simp only [triangle,cross,mul_sum,h,b,sum_add_distrib]
  rw [sum_comm (f:=fun i j => u j i)]

theorem triangle_add (n : ℕ) (p : ℕ → ℝ) (D P : Kernel) :
    triangle n p (fun i j => D i j + P i j) = triangle n p D + triangle n p P := by
  simp only [triangle,← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro j _
  split <;> ring

theorem triangle_mono {n : ℕ} {p : ℕ → ℝ} (a : ∀ i < n, 0 ≤ p i) {D P : Kernel}
    (b : ∀ i < n, ∀ j < n, i ≤ j → D i j ≤ P i j) :
    triangle n p D ≤ triangle n p P := by
  apply sum_le_sum
  intro i hi
  apply sum_le_sum
  intro j hj
  have m := mem_range.mp hi
  have r := mem_range.mp hj
  split
  · exact mul_le_mul_of_nonneg_left (b i m j r ‹_›) (mul_nonneg (a i m) (a j r))
  exact le_rfl

end Scan

end
end HP3D.Profile.Compact
