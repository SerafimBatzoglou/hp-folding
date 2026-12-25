module

public import HP3D.CompactMergeCheck

/-! A twelve-coordinate reparametrization of the common data and both scans. -/
@[expose] public section
namespace HP3D.Profile.Compact.Merge
open HP3D.Wide.Tensor
open Finset
noncomputable section

set_option maxRecDepth 12000
set_option maxHeartbeats 1800000

def coords (z : Stats) (n m u w J o a : ℝ) : ℕ → ℝ
  | 0 => 1-z.G-z.R
  | 1 => z.R-z.v/2
  | 2 => z.G-z.x-z.v
  | 3 => z.v-1/8
  | 4 => z.x-n
  | 5 => n-m
  | 6 => n-u-w+a
  | 7 => a
  | 8 => u-(n-m)-a
  | 9 => w-a
  | 10 => J-(n-m)
  | 11 => o
  | _ => 0

def eval (q : ℕ → ℝ) (f : Form) := Wide.Tensor.value 12 q f

theorem eval_list (q : ℕ → ℝ) (a b c d e f g h i j k l : ℤ) :
    eval q (readVector [a,b,c,d,e,f,g,h,i,j,k,l]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g+q 7*h+q 8*i+q 9*j+q 10*k+q 11*l := by
  simp only [eval,Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

structure Eligible (z : Stats) (n m u w J o a : ℝ) : Prop where
  nn : ∀ i, 0 ≤ coords z n m u w J o a i
  blocks : z.x+z.R ≤ z.G
  steep : z.offer 1 ≤ z.target
  plain : z.offer 2 ≤ z.target
  merged : u+w ≤ J+z.v
  free : z.v ≤ o+u+w
  limit : J+o ≤ z.v
  ratio : n ≤ 2*m
  left : u ≤ z.R
  right : w ≤ z.R

variable {z : Stats} {n m u w J o : ℝ}

theorem eligible (range : z.x+z.R ≤ z.G) (starts : z.G+z.R ≤ 1) (supply : z.v ≤ 2*z.R)
    (long : z.x+z.v ≤ z.G) (v : 1/8 ≤ z.v)
    (s : z.offer 1 ≤ z.target) (p : z.offer 2 ≤ z.target)
    (order : m ≤ n) (mn : n ≤ 2*m) (x : n ≤ z.x)
    (l : n-m ≤ u) (r : 0 ≤ w) (un : u ≤ n) (wm : w ≤ m)
    (U : u ≤ z.R) (W : w ≤ z.R) (uv : u ≤ z.v) (wv : w ≤ z.v) :
    Eligible z n m u w (max (n-m) (u+w-z.v)) (max 0 (z.v-u-w)) (min (u-(n-m)) w) := by
  have c : n-m ≤ max (n-m) (u+w-z.v) := le_max_left _ _
  have d : u+w-z.v ≤ max (n-m) (u+w-z.v) := le_max_right _ _
  have e : 0 ≤ max 0 (z.v-u-w) := le_max_left _ _
  have f : z.v-u-w ≤ max 0 (z.v-u-w) := le_max_right _ _
  have b : min (u-(n-m)) w ≤ u-(n-m) := min_le_left _ _
  have g : min (u-(n-m)) w ≤ w := min_le_right _ _
  have k : 0 ≤ min (u-(n-m)) w := le_min (sub_nonneg.mpr l) r
  have a : 0 ≤ n-u-w+min (u-(n-m)) w := by
    rcases le_total (u-(n-m)) w with h|h
    · rw [min_eq_left h]; linarith only [wm]
    rw [min_eq_right h]; linarith only [un]
  refine ⟨?_,range,s,p,by linarith only [d],by linarith only [f],?_,mn,U,W⟩
  · intro i
    unfold coords
    split <;> linarith
  rw [max_add]
  apply max_le <;> rw [add_max] <;> apply max_le <;> linarith

end
end HP3D.Profile.Compact.Merge
