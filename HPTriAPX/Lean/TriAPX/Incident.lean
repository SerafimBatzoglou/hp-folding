module
public import TriAPX.Pin

/-! A patch point near a pinned corner lies on one of its two
incident parts. Use the constant coordinate of the *visited* side.
No need to interpolate or clamp times past the ideal endpoint. -/
@[expose] public section
namespace TriAPX
open Projection

theorem opp_vec : ∀ i : Ray, vec (opp i) = -vec i := by decide +kernel

theorem ray_opp (i : Ray) (R : ℤ) : rayPoint (opp i) R = -rayPoint i R := by
  simp [rayPoint,opp_vec]

theorem off_face : ∀ j k i : Ray, NextRay j k → i ≠ j → i ≠ k →
    proj (axis (faceIndex j k)) (vec i) ≤ 0 := by decide +kernel

theorem axis_change {u : Site} (m : u ∈ axes) (x y o : Site) :
    |proj u (x-o) - proj u (y-o)| ≤ gauge (x-y) := by
  have a := axes_bound m (x-y)
  have b := axes_bound m (y-x)
  rw [gauge_flip] at b
  rw [proj_sub] at a b
  rw [abs_le,proj_sub,proj_sub]
  omega

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

theorem pin_near {u : Ray} {p z : Site}
    (pin : gauge (C.center R - p - rayPoint u R) ≤ 8*(E+10000*d))
    (hit : gauge (z-p) ≤ E) :
    gauge (z-W.start (W.dir.symm (opp u))) ≤ 8*(E+10000*d)+E := by
  have same : W.start (W.dir.symm (opp u))-p = C.center R-p-rayPoint u R := by
    rw [start,Equiv.apply_symm_apply,ray_opp,←sub_eq_add_neg,sub_right_comm]
  rw [←same,gauge_flip] at pin
  have := gauge_triangle z p (W.start (W.dir.symm (opp u)))
  omega

variable (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem col_change (j : Ray) (x y : Site) :
    |W.col j x - W.col j y| ≤ gauge (x-y) := by
  have h := axis_change (show W.back j ∈ axes from
    (coords _ _ (W.neighbors s per j)).2.2.1) x y (C.center R)
  rw [abs_le] at h
  rw [abs_le,col,col]
  omega

theorem incident {i j : Ray} {z : Site} {t : ℤ}
    (nearby : gauge (z-W.start i) ≤ 8*(E+10000*d)+E)
    (track : gauge (z-W.ideal j t) ≤ 1441*d) : i = j ∨ i = j+1 := by
  by_contra! h
  have := s.sizes
  have non := off_face _ _ _ (W.neighbors s per j)
    (W.dir.injective.ne h.1) (W.dir.injective.ne h.2)
  have low := W.row_track s per track
  have bound := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ R by omega) non
  have high : W.row j (W.start i) ≤ 0 := by
    rw [row,start,add_sub_cancel_left,proj_scale]
    exact bound
  have c : |W.row j z - W.row j (W.start i)| ≤ 8*(E+10000*d)+E :=
    (axis_change (axial (W.faceDir j)) z (W.start i) (C.center R)).trans nearby
  rw [abs_le] at c
  omega

theorem elapsed {i j : Ray} {z : Site} {t : ℤ}
    (nearby : gauge (z-W.start i) ≤ 8*(E+10000*d)+E)
    (track : gauge (z-W.ideal j t) ≤ 1441*d) :
    (i = j ∧ |t| ≤ 85000*d) ∨ (i = j+1 ∧ |t-W.gap j| ≤ 85000*d) := by
  have c := (W.col_change s per j z (W.start i)).trans nearby
  have a := W.col_track s per track
  unfold near at a
  have := s.sizes
  rcases W.incident s per nearby track with rfl|e
  · have q := (W.ideal_coords s per i 0).2
    rw [W.ideal_start] at q
    rw [q,abs_le] at c
    exact .inl ⟨rfl,abs_le.mpr (by omega)⟩
  have q := (W.ideal_coords s per j R).2
  rw [W.ideal_end,←e] at q
  rw [q,abs_le] at c
  have := W.lower (by omega) j
  have := W.upper (by omega) per j
  exact .inr ⟨e,abs_le.mpr (by omega)⟩

end Stops
end TriAPX
