module
public import TriAPX.Terminal

/-! The registered chart maps complete lattice balls onto complete
lattice balls. Include surjectivity so containment can be used in
either direction. -/
@[expose] public section
namespace TriAPX.Circuit.Registered
open Finset
variable {C : Circuit} {q : ℕ} {E R : ℤ} (r : C.Registered q E R)
include r

theorem onto (z : Site) : ∃ x, C.roofMap q E R x = z := by
  let jk := C.readCorners q E R
  refine ⟨liftAxes jk.1 jk.2 (z-(R/2,0)) + C.midpoint q R,?_⟩
  simp only [roofMap,add_sub_cancel_right,jk,axesMap.section_map r.directions,sub_add_cancel]

theorem injective : Function.Injective (C.roofMap q E R) := by
  intro x y h
  have a := r.metric x y
  rw [h,sub_self,show gauge 0 = 0 by decide +kernel] at a
  have := gauge_le.mp a.ge
  simp only [Prod.fst_sub,Prod.snd_sub] at this
  exact Prod.ext (by omega) (by omega)

theorem ball_image (z : Site) (t : ℤ) :
    (ball z t).image (C.roofMap q E R) = ball (C.roofMap q E R z) t := by
  ext v
  obtain ⟨x,rfl⟩ := r.onto v
  simp [mem_image,r.injective.eq_iff,mem_ball,r.metric]

end TriAPX.Circuit.Registered
