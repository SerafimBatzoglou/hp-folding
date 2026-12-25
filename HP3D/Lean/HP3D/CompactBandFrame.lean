module

public import HP3D.CompactPatternFactors
public import HP3D.CompactScanMeans

/-! Reconstruct the flow quantities needed to interpret the larger-match factors. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000
namespace Pattern
open HP3D.Profile.Compact.Scan
open HP3D.Wide

theorem eval13 (p : ℕ → ℝ) (a b c d e f g h i j k l m : ℤ) :
    Tensor.value 13 p (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l,m]) =
      p 0*a+p 1*b+p 2*c+p 3*d+p 4*e+p 5*f+p 6*g+p 7*h+p 8*i+p 9*j+p 10*k+p 11*l+p 12*m := by
  simp only [Tensor.value,sum_range_succ,sum_range_zero,zero_add]
  rfl

theorem eval14 (p : ℕ → ℝ) (a b c d e f g h i j k l m n : ℤ) :
    Tensor.value 14 p (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l,m,n]) =
      p 0*a+p 1*b+p 2*c+p 3*d+p 4*e+p 5*f+p 6*g+p 7*h+p 8*i+p 9*j+p 10*k+p 11*l+p 12*m+p 13*n := by
  simp only [Tensor.value,sum_range_succ,sum_range_zero,zero_add]
  rfl

structure Frame (iso : Bool) (axis : ℕ) (l b lo hi : ℝ) (z q : ℕ → ℝ) : Prop where
  pos : ∀ i, 0 ≤ q i
  eq : ∀ i < 10, q i = simplexPlus z b i
  linear : features b q = common z
  extra : ∀ j, q (10+j) = 20*(rates iso z j - if j = axis then lo else 0)
  good : ∀ i, 0 ≤ factor iso axis l b hi z i

theorem frame {P : ArcId → ℝ} {l b lo hi : ℝ} {iso : Bool} {axis : ℕ}
    (f : Flow P) (t : Middle.Input (col P) l b) (hb : 0 < b)
    (v : 1/200 ≤ col P 4) (a : lo ≤ rates iso (col P) axis) (u : rates iso (col P) axis ≤ hi) :
    Frame iso axis l b lo hi (col P) (coords iso axis lo b (col P)) := by
  refine ⟨positive f t hb a,(records iso axis lo (col P) hb).first,?_,?_,factors t v u⟩
  · rw [← recover_common (col P) hb]
    funext i
    unfold features
    split <;> norm_num [coords,simplexPlus,sum_range_succ]
  intro j
  simp [coords]

end Pattern
end
end HP3D.Profile.Compact
