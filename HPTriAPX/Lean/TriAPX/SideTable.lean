module
public import TriAPX.Projection

/-! Local direction table for either orientation of the ideal hexagon. -/
@[expose] public section
namespace TriAPX.Projection
open Finset

def axis : Ray → Site
  | 0 => (1,0)
  | 1 => (0,1)
  | 2 => (-1,1)
  | 3 => (-1,0)
  | 4 => (0,-1)
  | 5 => (1,-1)

def height (B : Hex) : Ray → ℤ
  | 0 => B.b
  | 1 => B.d
  | 2 => -B.l
  | 3 => -B.a
  | 4 => -B.c
  | 5 => B.h

def sharedAxis (i j : Ray) := if j = i+1 then axis (i+2) else axis (i+3)
def heading (i j : Ray) := if j = i+1 then i+2 else i+4
def faceIndex (i j : Ray) := if j = i+1 then i else j

theorem table : ∀ i j k : Ray, NextRay i j → NextRay j k → i ≠ k →
    sharedAxis j k ∈ axes ∧
    vec k - vec j = vec (heading j k) ∧
    sharedAxis i j + sharedAxis j k = normal (heading j k) ∧
    sharedAxis i j - sharedAxis j k = axis (faceIndex j k) := by decide +kernel

theorem height_sum (B : Hex) : ∑ i, height B i = B.total := by
  have s (g : Ray → ℤ) :
      ∑ i, g i = g 0 + (g 1 + (g 2 + (g 3 + (g 4 + g 5)))) := by
    simp only [Fin.sum_univ_succ,Finset.univ_eq_empty,Finset.sum_empty,add_zero]
    rfl
  rw [s]
  simp only [height,Hex.total,Hex.u,Hex.v,Hex.w]
  omega

theorem highest {B : Hex} {z : Site} (h : z ∈ B.sites) (i : Ray) :
    proj (axis i) z ≤ height B i := by
  rw [Hex.mem] at h
  unfold axialBox at h
  fin_cases i <;> simp [axis,proj,height] <;> omega

end TriAPX.Projection
