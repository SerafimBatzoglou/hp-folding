module
public import TriAPX.RoofMap

/-! A high rim site near the middle of the intended roof cannot lie
on a different part. Work with signed axial coordinates throughout. -/
@[expose] public section
namespace TriAPX
open Finset Projection

def inStrip (R x : ℤ) := |x - R/2| * 5000 ≤ R

namespace Stops
variable {C : Circuit} {E R d τ : ℤ} {q : ℕ} {i : Ray} (W : Stops C R d)
  (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem track_sample {i : Ray} {t : ℤ} (l : 0 ≤ t) (u : t ≤ W.gap i) :
    gauge (C.atTime ((W.time i : ℤ)+t) - W.ideal i t) ≤ 1441*d := by
  have r : t.toNat ≤ W.duration i := by have := W.duration_eq i; omega
  have a := W.sample_dist i (Nat.zero_le t.toNat)
  have b := W.sample_dist i r
  rw [W.sample_zero,Int.natCast_zero,sub_zero,Int.toNat_of_nonneg l] at a
  rw [W.sample_end,W.sample_zero,gauge_flip,W.duration_eq,Int.toNat_of_nonneg l] at b
  have h := W.track s per i _ _ a b
  rwa [sample,Int.toNat_of_nonneg l] at h

theorem unique_high {i j : Ray} {z : Site}
    (left : R ≤ 3 * W.col i z) (right : 3 * W.col i z ≤ 2*R)
    (lo : R-1441*d ≤ W.row i z) (hi : W.row i z ≤ R+16*d)
    (other : R-1441*d ≤ W.row j z) : j = i := by
  by_contra ne
  have := s.sizes
  have u := W.grid_other s per ((W.face_inj s per).ne ne)
    (show 0 ≤ W.col i z by omega) (show W.col i z ≤ W.row i z by omega)
  rw [W.lift s per] at u
  change W.row j z ≤ _ at u
  omega

namespace Shift
variable {W} (h : W.Shift q i τ)
include h

theorem mid_bounds :
    R-1441*d ≤ W.row i (C.midpoint q R) ∧
    near (τ+R/2) (W.col i (C.midpoint q R)) (1441*d) := by
  have := s.sizes
  obtain ⟨a,b,_⟩ := h.forward s per (RoofTime.half (by omega))
  have m := W.track_sample s per a b
  rw [←h.align] at m
  exact ⟨W.row_track s per m,W.col_track s per m⟩

variable (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ))
include mass

theorem on_roof {z : Site} (rim : z ∈ C.rim)
    (strip : inStrip R (C.roofMap q E R z).1)
    (top : 0 ≤ (C.roofMap q E R z).2) :
    ∃ u : ℤ, RoofTime R u ∧ C.atTime ((q : ℤ)+u) = z := by
  obtain ⟨x,y⟩ := h.coordinates s per mass z
  rw [x,inStrip,add_sub_cancel_right,abs_eq_max_neg] at strip
  rw [y] at top
  obtain ⟨height,col⟩ := h.mid_bounds s per
  unfold near at col
  have sm := abs_le.mp h.small
  have := s.sizes
  have hi : W.row i z ≤ R+16*d := by
    have a := ((C.dense per mass).balls s).1 (C.rim_subset rim)
    exact (axes_bound (axial _) _).trans (mem_ball.mp a)
  obtain ⟨n,hn,rfl⟩ := mem_image.mp rim
  obtain ⟨j,t,loc⟩ := W.locate (mem_range.mp hn)
  have tr := W.track s per j _ _ loc.2.2.2.1 loc.2.2.2.2
  have eq := W.unique_high s per (i := i) (by omega) (by omega) (by omega) hi
    (W.row_track s per tr)
  subst j
  have v := W.col_track s per tr
  unfold near at v
  refine ⟨t-τ,?_,?_⟩
  · rw [RoofTime,abs_eq_max_neg]
    omega
  rw [h.align,add_sub_cancel,←loc.1,liftTime]
  split
  · rw [C.period,C.at_index (mem_range.mp hn)]
  exact C.at_index (mem_range.mp hn)

end Shift
end Stops
end TriAPX
