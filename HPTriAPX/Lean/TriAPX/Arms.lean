module
public import TriAPX.Traversal

/-! The local packing problem for centers near a common attachment.
All integer coordinates are taken relative to that attachment. -/
@[expose] public section
namespace TriAPX
open Finset

structure Arm (b : ℤ) where
  z : Site
  r : ℤ
  margin : 0 ≤ b
  large : 100*b < r
  reach : gauge z ≤ r+b

namespace Arm
variable {b : ℤ} {x y z : Arm b}

def Far (x y : Arm b) := x.r + y.r - 2*b ≤ gauge (x.z-y.z)

theorem Far.symm (a : x.Far y) : y.Far x := by
  unfold Far
  rw [gauge_flip,add_comm]
  exact a

theorem Far.extremes (a : x.Far y) :
    ∃ u ∈ axes, x.r-3*b ≤ proj u x.z ∧ proj u y.z ≤ -y.r+3*b := by
  by_contra bad
  have small : gauge (x.z-y.z) ≤ x.r+y.r-2*b-1 := by
    rw [gauge_iff]
    intro u hu
    rw [proj_sub]
    have t := (axes_bound hu x.z).trans x.reach
    have neg : ∀ v ∈ axes, -v ∈ axes := by decide +kernel
    have q := (axes_bound (neg u hu) y.z).trans y.reach
    have e : proj (-u) y.z = -proj u y.z := by simp only [proj,Prod.fst_neg,Prod.snd_neg]; ring
    by_contra h
    exact bad ⟨u,hu,by omega,by omega⟩
  unfold Far at a
  omega

theorem Far.incompatible (a : y.Far z) {u : Site} (hu : u ∈ axes)
    (hy : proj u y.z ≤ -y.r+3*b) (hz : proj u z.z ≤ -z.r+3*b) : False := by
  have r := gauge_le.mp y.reach
  have t := gauge_le.mp z.reach
  have := y.margin
  have := y.large
  have := z.large
  have bad : gauge (y.z-z.z) ≤ y.r+z.r-2*b-1 := by
    simp only [gauge_le,Prod.fst_sub,Prod.snd_sub]
    simp only [axes,mem_insert,mem_singleton] at hu
    rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [proj] at hy hz <;> omega
  unfold Far at a
  omega

theorem axis_table : ∀ u ∈ axes, ∀ v ∈ axes, u ≠ v →
    u+v = 0 ∨ u+v ∈ axes ∨ ∃ i : Ray, u+v = normal i := by decide +kernel

def Aims (x : Arm b) (i : Ray) : Prop := gauge (x.z - rayPoint i x.r) ≤ 8*b

theorem two_supports {u v : Site} (hu : u ∈ axes) (hv : v ∈ axes) (ne : u ≠ v)
    (p : x.r-3*b ≤ proj u x.z) (q : x.r-3*b ≤ proj v x.z) :
    ∃ i, x.Aims i := by
  have high := proj_left u v x.z
  have mx := x.reach
  have := x.margin
  have := x.large
  rcases axis_table u hu v hv ne with h|h|⟨i,h⟩
  · rw [h,show proj 0 x.z = 0 by simp [proj]] at high
    omega
  · have := axes_bound h x.z
    omega
  refine ⟨i,?_⟩
  rw [h] at high
  have val : 2*x.r-6*b ≤ proj (normal i) x.z := by omega
  rw [gauge_le] at mx
  rw [Aims,gauge_le]
  fin_cases i <;>
    simp [normal,proj,rayPoint,vec,Prod.fst_sub,Prod.snd_sub] at val ⊢ <;> omega

theorem aim (a : x.Far y) (c : x.Far z) (t : y.Far z) : ∃ i, x.Aims i := by
  obtain ⟨u,hu,p,q⟩ := a.extremes
  obtain ⟨v,hv,r,s⟩ := c.extremes
  exact two_supports hu hv (fun eq => t.incompatible hu q (eq.symm ▸ s)) p r

theorem Aims.separated {i j : Ray} (hi : x.Aims i) (hj : y.Aims j) (a : x.Far y) :
    i ≠ j ∧ ¬NextRay i j := by
  obtain ⟨u,hu,p,q⟩ := a.extremes
  have h := axes_bound hu (x.z - rayPoint i x.r)
  rw [proj_sub,proj_scale] at h
  have k := axes_bound hu (rayPoint j y.r - y.z)
  rw [proj_sub,proj_scale,gauge_flip] at k
  have := x.margin
  have xl := x.large
  have yl := y.large
  unfold Aims at hi hj
  have pos : 0 < proj u (vec i) := by
    by_contra! t
    have := mul_nonpos_of_nonneg_of_nonpos (show 0 ≤ x.r by omega) t
    omega
  have neg : proj u (vec j) < 0 := by
    by_contra! t
    have := mul_nonneg (show 0 ≤ y.r by omega) t
    omega
  have test : ∀ v ∈ axes, ∀ i j : Ray, 0 < proj v (vec i) → proj v (vec j) < 0 →
      i ≠ j ∧ ¬NextRay i j := by decide +kernel
  exact test _ hu _ _ pos neg

end Arm
end TriAPX
