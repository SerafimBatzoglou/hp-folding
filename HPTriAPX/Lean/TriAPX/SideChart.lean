module
public import TriAPX.Window

/-! Integral coordinates in the basis of two adjacent corner rays.
The height is the sum of the coefficients. The column is the second
coefficient. -/
@[expose] public section
namespace TriAPX
open Finset Projection

theorem Projection.coords : ∀ j k : Ray, NextRay j k →
    proj (axis (faceIndex j k)) (vec j) = 1 ∧
    proj (axis (faceIndex j k)) (vec k) = 1 ∧
    sharedAxis k j ∈ axes ∧
    proj (sharedAxis k j) (vec j) = 0 ∧
    proj (sharedAxis k j) (vec k) = -1 := by decide +kernel

theorem Projection.other : ∀ j k i : Ray, NextRay j k → i ≠ faceIndex j k →
    (proj (axis i) (vec j) ≤ 0 ∧ proj (axis i) (vec k) ≤ 1) ∨
    (proj (axis i) (vec j) ≤ 1 ∧ proj (axis i) (vec k) ≤ 0) := by decide +kernel

theorem Projection.axial : ∀ j : Ray, axis j ∈ axes := by decide +kernel

theorem Projection.inside {B : Hex} {z : Site}
    (h : ∀ i, proj (axis i) z ≤ height B i) : z ∈ B.sites := by
  have := h 0
  have := h 1
  have := h 2
  have := h 3
  have := h 4
  have := h 5
  simp [Hex.mem,axialBox,proj,axis,height] at *
  omega

theorem Projection.level {B : Hex} {R d : ℤ} (bal : B.Balanced R d) (i : Ray) :
    near (height B i - proj (axis i) (B.center R)) R (16*d) := by
  obtain ⟨x,y,z,p,q⟩ := bal
  simp only [near,Hex.u,Hex.v,Hex.w,Hex.cut₁,Hex.cut₂] at x y z p q
  fin_cases i <;> simp [near,axis,height,Hex.center,proj] <;> omega

theorem proj_scaleSite (u v : Site) (r : ℤ) :
    proj u (scaleSite r v) = r*proj u v := by
  simp only [proj,scaleSite]
  ring

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

def back (i : Ray) := sharedAxis (W.dir (i+1)) (W.dir i)

noncomputable def row (i : Ray) (z : Site) :=
  proj (axis (W.faceDir i)) (z-C.center R)

noncomputable def col (i : Ray) (z : Site) := -proj (W.back i) (z-C.center R)

noncomputable def grid (i : Ray) (x y : ℤ) :=
  C.center R + (rayPoint (W.dir i) (y-x) + rayPoint (W.dir (i+1)) x)

theorem grid_coords (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (x y : ℤ) :
    W.row i (W.grid i x y) = y ∧ W.col i (W.grid i x y) = x := by
  obtain ⟨a,b,_,p,q⟩ := coords _ _ (W.neighbors s per i)
  simp only [row,col,faceDir,back,grid,add_sub_cancel_left,proj_add,proj_scale,a,b,p,q]
  omega

theorem ideal_coords (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (t : ℤ) :
    W.row i (W.ideal i t) = R ∧ W.col i (W.ideal i t) = t := by
  obtain ⟨a,b,_,p,q⟩ := coords _ _ (W.neighbors s per i)
  simp only [row,col,faceDir,back,ideal,start,side,add_assoc,add_sub_cancel_left,
    proj_add,proj_scale,proj_scaleSite,proj_sub,a,b,p,q]
  ring_nf
  simp

theorem grid_other (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    {i j : Ray} (ne : j ≠ W.faceDir i) {x y : ℤ} (lo : 0 ≤ x) (hi : x ≤ y) :
    proj (axis j) (W.grid i x y - C.center R) ≤ max x (y-x) := by
  rw [grid,add_sub_cancel_left,proj_add,proj_scale,proj_scale]
  rcases other _ _ j (W.neighbors s per i) ne with ⟨a,b⟩|⟨a,b⟩
  · apply le_trans _ (le_max_left _ _)
    linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left b lo]
  apply le_trans _ (le_max_right _ _)
  linarith only [mul_le_mul_of_nonneg_left a (sub_nonneg.mpr hi),mul_le_mul_of_nonneg_left b lo]

end Stops
end TriAPX
