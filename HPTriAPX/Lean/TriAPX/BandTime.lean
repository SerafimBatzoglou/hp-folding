module
public import TriAPX.Omissions

/-! A high point in a band belongs to its intended part of the circuit.
Its actual elapsed time is separated from the central time interval. -/
@[expose] public section
namespace TriAPX.Stops
open Finset Projection

def earlyLate (R w : ℤ) (e : Bool) (t : ℕ) : Prop :=
  (e = false → 2*(t : ℤ) < R-3*w) ∧ (e = true → R+3*w < 2*(t : ℤ))

variable {C : Circuit} {E R d w : ℤ} (W : Stops C R d)
variable (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
include s per

theorem row_track {i : Ray} {z : Site} {t : ℤ}
    (h : gauge (z-W.ideal i t) ≤ 1441*d) : R-1441*d ≤ W.row i z := by
  have a := (W.ideal_coords s per i t).1
  have b := axes_bound (axial (W.faceDir i)) (W.ideal i t-z)
  rw [gauge_flip,proj_sub] at b
  simp only [row,proj_sub] at a ⊢
  omega

theorem col_track {i : Ray} {z : Site} {t : ℤ}
    (h : gauge (z-W.ideal i t) ≤ 1441*d) : near t (W.col i z) (1441*d) := by
  have a := (W.ideal_coords s per i t).2
  have axis_mem : W.back i ∈ axes := (coords _ _ (W.neighbors s per i)).2.2.1
  have b := axes_bound axis_mem (W.ideal i t-z)
  have c := axes_bound axis_mem (z-W.ideal i t)
  rw [gauge_flip,proj_sub] at b
  rw [proj_sub] at c
  simp only [col,near,proj_sub] at a ⊢
  omega

variable (bal : C.box.Balanced R d) (m : Margin R d w)
include bal m

theorem band_time {p : Ray × Bool} {z : Site} (h : z ∈ W.band w p) (r : z ∈ C.rim) :
    ∃ t ≤ W.duration p.1, W.sample p.1 t = z ∧ earlyLate R w p.2 t := by
  obtain ⟨n,hn,rfl⟩ := mem_image.mp r
  obtain ⟨i,t,loc⟩ := W.locate (mem_range.mp hn)
  have tr := W.track s per i _ _ loc.2.2.2.1 loc.2.2.2.2
  have eq : i = p.1 := by
    apply W.face_inj s per
    by_contra ne
    have low := W.row_track s per tr
    unfold row at low
    have hi := (W.separation s per bal m h).2.2 _ ne
    have := m.pos
    omega
  subst i
  refine ⟨t.toNat,?_,W.sample_at (mem_range.mp hn) loc,?_⟩
  · have := loc.2.2.1
    unfold duration
    omega
  have a := W.col_track s per tr
  obtain ⟨x,hx,k,_,_,e⟩ := W.mem_band.mp h
  rw [←e,(W.cell_coords s per _ _ _).2] at a
  have hv := m.range hx
  have := m.lower
  have := m.pos
  have := loc.2.1
  unfold near at a
  exact ⟨fun l => by have := hv.2.2.1 l; omega,fun l => by have := hv.2.2.2 l; omega⟩

end TriAPX.Stops
