module
public import TriAPX.LatticeAxes

/-! An executable chart for the third circuit. Data are its ordered
vertices, patch time, error scale and radius. -/
@[expose] public section
namespace TriAPX
open Finset

namespace Circuit
variable (C : Circuit)

def midpoint (q : ℕ) (R : ℤ) := C.atTime ((q : ℤ)+R/2)

def roofMap (q : ℕ) (E R : ℤ) (z : Site) :=
  let jk := C.readCorners q E R
  axesMap jk.1 jk.2 (z-C.midpoint q R) + (R/2,0)

theorem roof_mid (q : ℕ) (E R : ℤ) :
    C.roofMap q E R (C.midpoint q R) = (R/2,0) := by
  simp [roofMap,axesMap,proj]

end Circuit

namespace Stops
variable {C : Circuit} {E R d τ : ℤ} {q : ℕ} {i : Ray} (W : Stops C R d)

theorem lift (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E) (i : Ray) (z : Site) :
    W.grid i (W.col i z) (W.row i z) = z := by
  have a := axesMap.retraction (W.neighbors s per i) (z-C.center R)
  change C.center R + liftAxes (W.dir i) (W.dir (i+1))
    (axesMap (W.dir i) (W.dir (i+1)) (z-C.center R)) = z
  rw [a,add_sub_cancel]

theorem row_change (i : Ray) (x y : Site) : |W.row i x - W.row i y| ≤ gauge (x-y) :=
  axis_change (Projection.axial _) x y _

namespace Shift
variable {W} (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
  (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (h : W.Shift q i τ)
include s per mass h

theorem mapped (z : Site) : C.roofMap q E R z =
    axesMap (W.dir i) (W.dir (i+1)) (z-C.midpoint q R) + (R/2,0) := by
  simp only [Circuit.roofMap,h.read_exact s per mass]

theorem coordinates (z : Site) :
    (C.roofMap q E R z).1 = W.col i z - W.col i (C.midpoint q R) + R/2 ∧
    (C.roofMap q E R z).2 = W.row i z - W.row i (C.midpoint q R) := by
  rw [h.mapped s per mass]
  simp only [axesMap,col,back,row,faceDir,proj_sub,Prod.fst_add,Prod.snd_add]
  omega

theorem isometry (z v : Site) :
    gauge (C.roofMap q E R z - C.roofMap q E R v) = gauge (z-v) := by
  rw [h.mapped s per mass,h.mapped s per mass,add_sub_add_right_eq_sub,
    axesMap.distance (W.neighbors s per i),sub_sub_sub_cancel_right]

theorem position {t : ℤ} (win : RoofTime R t) :
    gauge (C.roofMap q E R (C.atTime ((q : ℤ)+t)) - (t,0)) < 5*E := by
  have := s.sizes
  have m := W.neighbors s per i
  have a := h.roof s per mass (RoofTime.half (by omega)) win
  rw [sub_add_eq_sub_sub,←axesMap.norm m,axesMap.sub,axesMap.scale,
    side,axesMap.horizontal m] at a
  rw [h.mapped s per mass]
  have eq (x : Site) : x + (R/2,0) - (t,0) = x - scaleSite (t-R/2) (1,0) := by
    simp [scaleSite,Prod.ext_iff]
    omega
  rwa [eq]

end Shift
end Stops
end TriAPX
