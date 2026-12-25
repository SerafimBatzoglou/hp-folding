module

public import SquareHP.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Integer choice of the trim width. Neither the activation radius
    nor the wall span has to be divisible by the scale denominator. -/
@[expose] public section
namespace SquareHP

def margin (K z : ℤ) := z / (4*K)

structure Precision (K z w : ℤ) : Prop where
  large : 100 ≤ K
  weight : 100 ≤ w
  scale : 100*K^2*w ≤ z

namespace Precision
variable {K z w : ℤ} (H : Precision K z w)
include H

theorem coarse : 100*K*w ≤ z := by
  have h := H.large
  have k : K ≤ K^2 := by nlinarith
  have m := mul_le_mul_of_nonneg_right k (show 0 ≤ w by have := H.weight; omega)
  linarith only [H.scale,m]

theorem lower : 10000*w ≤ z := by
  have m := mul_le_mul_of_nonneg_right H.large (show 0 ≤ w by have := H.weight; omega)
  linarith only [H.coarse,m]

theorem round :
    0 < margin K z ∧ 4*K*margin K z ≤ z ∧ z ≤ 5*K*margin K z ∧
    20*K*w ≤ margin K z := by
  have a := H.large
  have b := H.weight
  have p : 0 < 4*K := by omega
  have r : 4*K*margin K z ≤ z := by
    rw [mul_comm]
    exact Int.ediv_mul_le z p.ne'
  have t : z < 4*K*margin K z + 4*K := by
    unfold margin
    have := Int.emod_lt_of_pos z p
    have := Int.emod_add_mul_ediv z (4*K)
    omega
  have g := mul_le_mul_of_nonneg_left b (show 0 ≤ K by omega)
  have lo : 20*K ≤ z := by linarith only [a,g,H.coarse]
  have q : 4 ≤ margin K z := by
    by_contra! bad
    have h := mul_lt_mul_of_pos_left bad p
    linarith only [lo,h,t]
  have u := mul_le_mul_of_nonneg_left q (show 0 ≤ K by omega)
  have high : z ≤ 5*K*margin K z := by linarith only [t,u]
  refine ⟨by omega,r,high,?_⟩
  apply le_of_mul_le_mul_left _ (show 0 < 5*K by omega)
  linarith only [H.scale,high]

theorem sizes : 2000*w ≤ margin K z ∧ 400*margin K z ≤ z := by
  obtain ⟨p,r,_,h⟩ := H.round
  have u := mul_le_mul_of_nonneg_right H.large p.le
  have b := mul_le_mul_of_nonneg_right H.large (show 0 ≤ w by have := H.weight; omega)
  constructor <;> linarith only [r,h,u,b]

theorem square : 4*w*z ≤ (margin K z)^2 := by
  obtain ⟨p,_,q,h⟩ := H.round
  have b := mul_le_mul_of_nonneg_left q (show 0 ≤ w by have := H.weight; omega)
  have m := mul_le_mul_of_nonneg_right h p.le
  linarith only [m,b]

theorem small {e : ℤ} (nonneg : 0 ≤ e) (le : 5*e ≤ 6*w) :
    e*(2*z+2*margin K z+e)+2 < (margin K z)^2 := by
  have a := H.sizes
  have b := H.weight
  have c := H.lower
  have big := mul_le_mul_of_nonneg_right b (show 0 ≤ z by omega)
  have t := mul_le_mul_of_nonneg_right le (show 0 ≤ z by omega)
  have u := mul_le_mul_of_nonneg_left
    (show 2*z+2*margin K z+e ≤ 3*z by omega) nonneg
  linarith only [t,u,H.square,big,c,b]

end Precision

namespace Rails.Size.Program.Cell.Room
open Scan
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word}
  {C : B.Cell f} {D : Box} {m : ℕ} {z e K w : ℤ} (R : C.Room D m z e)
include R

theorem precise (p : Precision K z w) (le : 5*e ≤ 6*w) :
    Budget C.value C.contour D (margin K z) ∧
    z-margin K z < D.width ∧ D.width < z+margin K z ∧
    z-margin K z < D.height ∧ D.height < z+margin K z := by
  have pos := p.round.1
  have h := p.small R.dense.margin le
  have := p.sizes
  refine ⟨R.budget pos (by omega) h,R.dense.trim_scale pos ?_⟩
  have k := mul_nonneg R.dense.margin pos.le
  linarith only [h,k]

end Rails.Size.Program.Cell.Room
end SquareHP
