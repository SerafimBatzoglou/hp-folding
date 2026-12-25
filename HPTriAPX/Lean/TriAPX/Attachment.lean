module
public import TriAPX.Arms

/-! An inner radius ball lies strictly off the boundary. Disjoint
interiors give separation of their centers by the lattice metric. -/
@[expose] public section
namespace TriAPX
open Finset

theorem descent {z : Site} (p : 0 < gauge z) :
    ∃ v ∈ dirs, gauge (z-v) ≤ gauge z - 1 := by
  obtain ⟨x,y⟩ := z
  have s := gauge_le.mp (le_refl (gauge (x,y)))
  simp only at s
  by_cases xp : 0 < x
  · by_cases yp : 0 < y
    · refine ⟨(1,1),by decide,?_⟩
      simp [gauge_le]; omega
    refine ⟨(1,0),by decide,?_⟩
    simp [gauge_le]; omega
  by_cases yp : 0 < y
  · refine ⟨(0,1),by decide,?_⟩
    simp [gauge_le]; omega
  by_cases xz : x = 0
  · by_cases yz : y = 0
    · simp [xz,yz,gauge] at p
    refine ⟨(0,-1),by decide,?_⟩
    simp [gauge_le]; omega
  by_cases yz : y = 0
  · refine ⟨(-1,0),by decide,?_⟩
    simp [gauge_le]; omega
  refine ⟨(-1,-1),by decide,?_⟩
  simp [gauge_le]; omega

theorem meet_balls {x y : Site} {r s : ℤ} (hr : 0 ≤ r) (hs : 0 ≤ s)
    (le : gauge (y-x) ≤ r+s) : ∃ z, z ∈ ball x r ∧ z ∈ ball y s := by
  by_cases h : gauge (y-x) ≤ s
  · refine ⟨x,mem_ball.mpr (by simpa [gauge] using hr),mem_ball.mpr ?_⟩
    rw [gauge_flip]; exact h
  obtain ⟨v,hv,drop⟩ := descent (show 0 < gauge (y-x) by omega)
  rw [←sub_add_eq_sub_sub] at drop
  obtain ⟨z,hz,k⟩ := meet_balls (x := x+v) (y := y) (r := r-1)
    (by omega) hs (by omega)
  refine ⟨z,mem_ball.mpr ?_,k⟩
  have a := gauge_triangle z (x+v) x
  rw [add_sub_cancel_left] at a
  have := gauge_dir hv
  rw [mem_ball] at hz
  omega
termination_by r.toNat
decreasing_by omega

noncomputable def Circuit.openSites (C : Circuit) := C.disk \ C.rim

/-- The error budget b includes the distance to p and the allowed
inner radius loss. Different cycles can use different E, R and d. -/
structure Attached (p : Site) (b : ℤ) where
  C : Circuit
  E : ℤ
  R : ℤ
  d : ℤ
  scale : Scale E R d
  per : (C.len : ℤ) ≤ 6*R+E
  mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)
  large : 100*b < R
  touch : ∃ x ∈ C.rim, gauge (x-p) + 10000*d ≤ b

namespace Attached
variable {p : Site} {b : ℤ} (A : Attached p b)

theorem margin : 10000*A.d ≤ b := by
  obtain ⟨x,_,hx⟩ := A.touch
  have := gauge_nonneg (x-p)
  omega

theorem reach : gauge (A.C.center A.R-p) ≤ A.R+b := by
  obtain ⟨x,hx,e⟩ := A.touch
  have h := (A.C.shape A.scale A.per A.mass).2.1 (A.C.rim_subset hx)
  rw [mem_ball,gauge_flip] at h
  have := A.scale.positive
  have := gauge_triangle (A.C.center A.R) x p
  omega

noncomputable def arm : Arm b where
  z := A.C.center A.R-p
  r := A.R
  margin := by have := A.margin; have := A.scale.positive; omega
  large := A.large
  reach := A.reach

theorem strict_inner : ball (A.C.center A.R) (A.R-b) ⊆ A.C.openSites := by
  obtain ⟨W⟩ := A.C.stops A.scale A.per A.mass
  intro z hz
  have h : z ∈ ball (A.C.center A.R) (A.R-10000*A.d) := by
    rw [mem_ball] at hz ⊢
    have := A.margin
    omega
  exact mem_sdiff.mpr ⟨A.C.inner A.scale A.per A.mass h,
    fun x => disjoint_left.mp (W.inner_clear A.scale A.per) x h⟩

theorem far (B : Attached p b) (dis : Disjoint A.C.openSites B.C.openSites) :
    A.arm.Far B.arm := by
  change A.R+B.R-2*b ≤ gauge (A.C.center A.R-p-(B.C.center B.R-p))
  rw [sub_sub_sub_cancel_right]
  have := A.arm.margin
  have := A.large
  have := B.large
  by_contra bad
  obtain ⟨z,hz,k⟩ := meet_balls (x := B.C.center B.R) (y := A.C.center A.R)
    (r := B.R-b) (s := A.R-b) (by omega) (by omega) (by omega)
  exact disjoint_left.mp dis (A.strict_inner k) (B.strict_inner hz)

end Attached
end TriAPX
