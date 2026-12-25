module

public import HP3D.CompactSlotFrame

/-! The twelve nonnegative coordinates and the seventeen auxiliary graph counts. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

set_option maxRecDepth 10000
set_option maxHeartbeats 1800000

namespace Slot

open Local.Batch.Quotient (observe)

def meet (z : ℕ → ℝ) := min (z 61-(z 29-z 315)) (z 347)

def coords (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => 1-z 2-z 3
  | 1 => z 3-z 4/2
  | 2 => z 2-z 1-z 4
  | 3 => z 4-1/10
  | 4 => z 1-z 29
  | 5 => z 29-z 315
  | 6 => z 29-z 61-z 347+meet z
  | 7 => meet z
  | 8 => z 61-(z 29-z 315)-meet z
  | 9 => z 347-meet z
  | 10 => Merge.loss z 0
  | 11 => Merge.loss z 286
  | _ => 0

def aux (z : ℕ → ℝ) : ℕ → ℝ
  | 0 => z 5
  | 1 => z 6
  | 2 => z 7
  | 3 => z 8
  | 4 => z 23
  | 5 => z 300
  | 6 => z 301
  | 7 => z 31
  | 8 => z 317
  | 9 => z 39
  | 10 => z 325
  | 11 => z 40
  | 12 => z 326
  | 13 => z 42
  | 14 => z 328
  | 15 => z 64
  | 16 => z 350
  | _ => 0

variable {z : ℕ → ℝ} {l b : ℝ}

theorem Input.nn (h : Input z l b) (e : z 315 ≤ z 29) (i : ℕ) : 0 ≤ coords z i := by
  have a : 0 ≤ meet z := le_min (sub_nonneg.mpr h.first.delta) (h.pos _)
  have c : meet z ≤ z 61-(z 29-z 315) := min_le_left _ _
  have d : meet z ≤ z 347 := min_le_right _ _
  have f : 0 ≤ z 29-z 61-z 347+meet z := by
    unfold meet
    rcases le_total (z 61-(z 29-z 315)) (z 347) with q|q
    · rw [min_eq_left q]
      linarith only [show z 347 ≤ z 315 from h.second.un]
    rw [min_eq_right q]
    linarith only [show z 61 ≤ z 29 from h.first.un]
  have g : z 2+z 3 ≤ 1 := h.stats.starts
  have k : z 4 ≤ 2*z 3 := h.stats.supply
  have u : z 1+z 4 ≤ z 2 := h.stats.longs
  have v : z 29 ≤ z 1 := h.first.nx
  have w := h.vmin
  have s := h.first.loss0
  have t := h.second.loss0
  unfold coords
  split <;> linarith only [a,c,d,f,g,k,u,v,w,s,t,e]

theorem Input.ny (h : Input z l b) (i : ℕ) : 0 ≤ aux z i := by
  unfold aux
  split <;> first | exact h.pos _ | exact le_rfl

theorem eval12 (q : ℕ → ℝ) (a b c d e f g h i j k l : ℤ) :
    HP3D.Wide.Tensor.value 12 q (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g+q 7*h+q 8*i+q 9*j+q 10*k+q 11*l := by
  simp only [HP3D.Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

theorem eval17 (q : ℕ → ℝ) (a b c d e f g h i j k l m n o p s : ℤ) :
    HP3D.Wide.Tensor.value 17 q (Merge.readVector [a,b,c,d,e,f,g,h,i,j,k,l,m,n,o,p,s]) =
      q 0*a+q 1*b+q 2*c+q 3*d+q 4*e+q 5*f+q 6*g+q 7*h+q 8*i+q 9*j+q 10*k+q 11*l+q 12*m+q 13*n+q 14*o+q 15*p+q 16*s := by
  simp only [HP3D.Wide.Tensor.value,Finset.sum_range_succ,Finset.sum_range_zero,zero_add]
  rfl

end Slot

end
end HP3D.Profile.Compact
