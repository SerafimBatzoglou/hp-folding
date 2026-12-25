module
public import TriAPX.Balls

/-! A little ball near each ideal corner contains more sites than
the entire omission budget. Maximize the associated linear functional
to move a covered site out to the cycle. -/
@[expose] public section
namespace TriAPX
open Finset

def rayPoint (i : Ray) (r : ℤ) : Site := (r*(vec i).1,r*(vec i).2)

def normal : Ray → Site
  | 0 => (2,-1)
  | 1 => (1,1)
  | 2 => (-1,2)
  | 3 => (-2,1)
  | 4 => (-1,-1)
  | 5 => (1,-2)

theorem ray_norm (i : Ray) {r : ℤ} (hr : 0 ≤ r) : gauge (rayPoint i r) ≤ r := by
  fin_cases i <;> simp [gauge_le,rayPoint,vec] <;> omega

theorem normal_step : ∀ i : Ray, vec i ∈ dirs ∧ proj (normal i) (vec i) = 2 :=
  by decide +kernel

theorem normal_bound (i : Ray) (z : Site) :
    -2*gauge z ≤ proj (normal i) z ∧ proj (normal i) z ≤ 2*gauge z := by
  have := gauge_le.mp (le_refl (gauge z))
  fin_cases i <;> simp [proj,normal] <;> omega

theorem normal_ray (i : Ray) (r : ℤ) : proj (normal i) (rayPoint i r) = 2*r := by
  fin_cases i <;> simp [proj,normal,rayPoint,vec] <;> omega

theorem near_corner {z : Site} {R d : ℤ} {i : Ray} (hp : 0 < d)
    (hi : gauge z ≤ R+16*d) (lo : 2*R-40*d ≤ proj (normal i) z) :
    gauge (z-rayPoint i R) ≤ 120*d := by
  rw [gauge_le] at hi ⊢
  fin_cases i <;>
    simp [normal,proj,rayPoint,vec,Prod.fst_sub,Prod.snd_sub] at lo ⊢ <;> omega

theorem covered_site {o : Site} {d R : ℤ} {X : Finset Site} (i : Ray)
    (hp : 0 < d) (r : 18*d ≤ R)
    (miss : ((ball o (R-16*d) \ X).card : ℤ) ≤ 4*d^2) :
    ∃ v ∈ X, 2*R-40*d ≤ proj (normal i) (v-o) := by
  let u := o + rayPoint i (R-18*d)
  have large : (ball o (R-16*d) \ X).card < (ball u (2*d)).card := by
    apply Int.ofNat_lt.mp
    rw [ball_card _ (by omega)]
    linarith only [miss,hp,sq_nonneg d]
  obtain ⟨v,hv,m⟩ := exists_mem_notMem_of_card_lt_card large
  rw [mem_ball] at hv
  have small : v ∈ ball o (R-16*d) := by
    rw [mem_ball]
    have l : gauge (u-o) ≤ R-18*d := by
      rw [show u-o = rayPoint i (R-18*d) from add_sub_cancel_left ..]
      exact ray_norm i (by omega)
    have := gauge_triangle v u o
    omega
  refine ⟨v,Classical.byContradiction fun h => m (mem_sdiff.mpr ⟨small,h⟩),?_⟩
  have t := (normal_bound i (v-u)).1
  have e : v-o = v-u + rayPoint i (R-18*d) := by
    unfold u
    rw [sub_add_eq_sub_sub,sub_add_cancel]
  rw [e,proj_add,normal_ray]
  omega

namespace Circuit
variable {E R d : ℤ} (C : Circuit)

theorem corner (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (mass : 3*R^2-E*R ≤ (C.disk.card : ℤ)) (i : Ray) :
    ∃ j < C.len, gauge (C.p j - (C.center R + rayPoint i R)) ≤ 120*d := by
  obtain ⟨outer,miss⟩ := (C.dense per mass).balls s
  have pos := s.positive
  have := s.sizes
  obtain ⟨z,hz,p⟩ := covered_site i pos (by omega : 18*d ≤ R) miss
  obtain ⟨a,b⟩ := normal_step i
  obtain ⟨v,hv,hr,top⟩ := C.sealed.peak ⟨z,hz⟩ (normal i) (vec i) a (by omega)
  obtain ⟨j,hj,rfl⟩ := mem_image.mp hr
  refine ⟨j,mem_range.mp hj,?_⟩
  rw [sub_add_eq_sub_sub]
  apply near_corner pos (mem_ball.mp (outer hv))
  rw [proj_sub] at p ⊢
  have := top z hz
  omega

end Circuit
end TriAPX
