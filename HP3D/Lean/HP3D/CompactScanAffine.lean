module

public import HP3D.CompactScanCube
public import HP3D.CompactScanMeans

/-! Recover the four statistics in the cubic deduction forms after adding the optional coordinate. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Scan

open HP3D.Wide

theorem eval10 (p : ℕ → ℝ) (a b c d e f g h i j : ℤ) :
    Tensor.value 10 p (Merge.readVector [a,b,c,d,e,f,g,h,i,j]) =
      p 0*a+p 1*b+p 2*c+p 3*d+p 4*e+p 5*f+p 6*g+p 7*h+p 8*i+p 9*j := by
  simp only [Tensor.value,sum_range_succ,sum_range_zero,zero_add]
  rfl

theorem eval11 (p : ℕ → ℝ) (a b c d e f g h i j k : ℤ) :
    Tensor.value 11 p (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k]) =
      p 0*a+p 1*b+p 2*c+p 3*d+p 4*e+p 5*f+p 6*g+p 7*h+p 8*i+p 9*j+p 10*k := by
  simp only [Tensor.value,sum_range_succ,sum_range_zero,zero_add]
  rfl

structure AffineInput (p : ℕ → ℝ) (l b x g M : ℝ) : Prop where
  pos : ∀ i, 0 ≤ p i
  mass : ∑ i ∈ range 10, p i = 1
  ten : p 10 ≤ 1/10
  long : features b p 1 = x
  gap : features b p 2 = g
  group : features b p 3 = M
  nonneg : ∀ i, 0 ≤ projected l b x g M i

theorem affine_input {P : ArcId → ℝ} {l b : ℝ} (f : Flow P)
    (h : Middle.Input (col P) l b) (pos : 0 < b) (cap : col P 4 ≤ 1/200) :
    AffineInput (simplexPlus (col P) b) l b (col P 1) (col P 2) (groups (col P)) := by
  obtain ⟨a,t⟩ := extra_simplex f h pos
  have e := recover_common (col P) pos
  refine ⟨a,t,extra h cap,?_,?_,?_,projected_nonneg h cap⟩
  · change _ = common (col P) 1
    rw [← e]
    norm_num [features,simplexPlus]
  · change _ = common (col P) 2
    rw [← e]
    norm_num [features,simplexPlus,sum_range_succ]
  · change _ = common (col P) 3
    rw [← e]
    norm_num [features,simplexPlus]

end Scan

end
end HP3D.Profile.Compact
