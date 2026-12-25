module

public import HP3D.CompactRun

/-! Retain the discount for runs of unmatched gaps that are not immediately followed by a matched long in the corresponding scan. -/
@[expose] public section
namespace HP3D.Profile.Compact
open Finset Local.Mask.Poly
open scoped Classical
noncomputable section

namespace Run
variable {p : ArcId → ℝ} (h : Flow p)
include h

theorem identities :
    col p 1 = col p 29 + col p 26 ∧ col p 1 = col p 315 + col p 312 ∧
    col p 28 + col p 29 = col p 1 + col p 61 ∧
    col p 314 + col p 315 = col p 1 + col p 347 ∧
    col p 61 ≤ col p 4 ∧ col p 347 ≤ col p 4 := by
  obtain ⟨a,b,c,d,e,f⟩ := checked
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have t := Dual.Bound.exactSum a h
    norm_num [n,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.exactSum b h
    norm_num [m,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.exactSum c h
    norm_num [u,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.exactSum d h
    norm_num [w,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound e h
    norm_num [v,Dual.amount] at t
    linarith only [t]
  · have t := Dual.Bound.sound f h
    norm_num [vR,Dual.amount] at t
    linarith only [t]

def discount (z : ℕ → ℝ) := z 29 - z 61 + (z 315 - z 347)

theorem recovered :
    0 ≤ col p 29 - col p 61 ∧ 0 ≤ col p 315 - col p 347 ∧
    col p 29 + col p 315 - 2*col p 4 ≤ discount (col p) := by
  obtain ⟨_,_,u',v',a,b⟩ := identities h
  obtain ⟨_,k,_,l,_,_⟩ := Prices.limits h
  unfold discount
  exact ⟨by linarith only [u',k],by linarith only [v',l],by linarith only [a,b]⟩

theorem upper :
    Credits.loss (col p) ≤
      (9*col p 1 - discount (col p)) * (col p 2 + col p 4) := by
  obtain ⟨a,_,b,_,e,f⟩ := Prices.limits h
  obtain ⟨_,_,r,s,_,_⟩ := identities h
  have x := (h.unit 1).1
  have y := add_nonneg (h.unit 2).1 (h.unit 4).1
  have u' := mul_le_mul a f (h.unit 311).1 x
  have v' := mul_le_mul e b (h.unit 310).1 y
  have w' := mul_le_mul_of_nonneg_left f (h.unit 28).1
  have t := mul_le_mul_of_nonneg_right e (h.unit 314).1
  have j : 9*col p 1 - discount (col p) = 7*col p 1 + col p 28 + col p 314 := by
    unfold discount
    linarith only [r,s]
  rw [j,Credits.loss]
  linarith only [u',v',w',t]

theorem lower :
    7/2 + col p 2 - (9*col p 1 - discount (col p)) * (col p 2 + col p 4) +
      Credits.sum (col p) Credits.savings / 16 ≤ score (col p) := by
  linarith only [Credits.lower h,upper h]

end Run

end
end HP3D.Profile.Compact
