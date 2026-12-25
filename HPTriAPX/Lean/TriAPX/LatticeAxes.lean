module
public import TriAPX.Readout

/-! Coordinate changes for a pair of adjacent corner directions.
The x axis goes along the side. The y axis points toward the first
corner. Reversing the orientation is allowed. -/
@[expose] public section
namespace TriAPX
open Projection

def axesMap (j k : Ray) (z : Site) : Site :=
  (-proj (sharedAxis k j) z, proj (axis (faceIndex j k)) z)

def liftAxes (j k : Ray) (z : Site) : Site :=
  rayPoint j (z.2-z.1) + rayPoint k z.1

namespace axesMap
variable (j k : Ray)

theorem add (x y : Site) : axesMap j k (x+y) = axesMap j k x + axesMap j k y := by
  simp [axesMap,proj_add,Prod.ext_iff]
  omega

theorem sub (x y : Site) : axesMap j k (x-y) = axesMap j k x - axesMap j k y := by
  simp [axesMap,proj_sub,Prod.ext_iff]
  omega

theorem scale (t : ℤ) (x : Site) :
    axesMap j k (scaleSite t x) = scaleSite t (axesMap j k x) := by
  simp [axesMap,scaleSite,proj,Prod.ext_iff]
  constructor <;> ring

variable {j k} (h : NextRay j k)
include h

theorem horizontal : axesMap j k (vec k-vec j) = (1,0) := by
  obtain ⟨a,b,_,c,d⟩ := coords _ _ h
  simp [axesMap,proj_sub,a,b,c,d]

theorem vertical : axesMap j k (vec j) = (0,1) := by
  obtain ⟨a,_,_,b,_⟩ := coords _ _ h
  simp [axesMap,a,b]

theorem section_map (z : Site) : axesMap j k (liftAxes j k z) = z := by
  obtain ⟨a,b,_,c,d⟩ := coords _ _ h
  simp [axesMap,liftAxes,proj_add,proj_scale,a,b,c,d]

theorem norm (z : Site) : gauge (axesMap j k z) = gauge z := by
  have eq (r : ℤ) : gauge (axesMap j k z) ≤ r ↔ gauge z ≤ r := by
    rcases h with rfl|rfl
    · fin_cases j <;> simp [gauge_le,axesMap,proj,axis,sharedAxis,faceIndex] <;> omega
    fin_cases k <;> simp [gauge_le,axesMap,proj,axis,sharedAxis,faceIndex] <;> omega
  exact le_antisymm ((eq _).mpr le_rfl) ((eq _).mp le_rfl)

theorem distance (x y : Site) : gauge (axesMap j k x-axesMap j k y) = gauge (x-y) := by
  rw [←sub,norm h]

theorem injective : Function.Injective (axesMap j k) := by
  intro x y e
  have t := distance h x y
  rw [e,sub_self,show gauge 0 = 0 by decide +kernel] at t
  have a := gauge_le.mp t.ge
  simp only [Prod.fst_sub,Prod.snd_sub] at a
  exact Prod.ext (by omega) (by omega)

theorem retraction (z : Site) : liftAxes j k (axesMap j k z) = z :=
  injective h (section_map h _)

end axesMap
end TriAPX
