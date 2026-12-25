module
public import TriAPX.Witnesses

/-! A path between two corner witnesses cannot pass deep inside
the ball without a proportionate loss of perimeter. -/
@[expose] public section
namespace TriAPX
open Finset

theorem axes_bound {u : Site} (hu : u ∈ axes) (z : Site) : proj u z ≤ gauge z := by
  have := gauge_le.mp (le_refl (gauge z))
  simp only [axes,mem_insert,mem_singleton] at hu
  rcases hu with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [proj] <;> omega

theorem gauge_dir {v : Site} (hv : v ∈ dirs) : gauge v ≤ 1 := by
  have t : ∀ z ∈ dirs, gauge z ≤ 1 := by decide +kernel
  exact t _ hv

theorem proj_scale (u : Site) (i : Ray) (r : ℤ) :
    proj u (rayPoint i r) = r * proj u (vec i) := by
  simp only [proj,rayPoint]
  ring

theorem proj_left (u v z : Site) : proj (u+v) z = proj u z + proj v z := by
  simp only [proj,Prod.fst_add,Prod.snd_add]
  ring

abbrev NextRay (i j : Ray) := j = i+1 ∨ i = j+1

theorem detour_table : ∀ i j : Ray, i ≠ j →
    ∃ u ∈ axes, ∃ v ∈ axes, proj u (vec i) = 1 ∧ proj v (vec j) = 1 ∧
      (u+v = 0 ∨ (NextRay i j ∧ u+v ∈ axes)) := by decide +kernel

def Witness (o : Site) (R d : ℤ) (i : Ray) (x : Site) :=
  gauge (x - (o + rayPoint i R)) ≤ 120*d

namespace Witness
variable {o x y : Site} {R d : ℤ} {i j : Ray}

theorem high (w : Witness o R d i x) {u : Site} (hu : u ∈ axes)
    (p : proj u (vec i) = 1) (z : Site) :
    R-120*d ≤ gauge (x-z) + proj u (z-o) := by
  have a := axes_bound hu (o+rayPoint i R-x)
  rw [gauge_flip,proj_sub,proj_add,proj_scale,p,mul_one] at a
  have b := axes_bound hu (x-z)
  rw [proj_sub] at b ⊢
  unfold Witness at w
  omega

theorem detour (a : Witness o R d i x) (b : Witness o R d j y) (ne : i ≠ j) (z : Site) :
    2*R-240*d ≤ gauge (x-z) + gauge (z-y) + gauge (z-o) ∧
    (¬ NextRay i j → 2*R-240*d ≤ gauge (x-z) + gauge (z-y)) := by
  obtain ⟨u,hu,v,hv,pi,pj,t⟩ := detour_table i j ne
  have hx := a.high hu pi z
  have hy := b.high hv pj z
  rw [gauge_flip] at hy
  have p := proj_left u v (z-o)
  rcases t with eq|⟨adj,mem⟩
  · rw [eq,show proj 0 (z-o) = 0 by simp [proj]] at p
    have := gauge_nonneg (z-o)
    exact ⟨by omega,fun _ => by omega⟩
  have := axes_bound mem (z-o)
  exact ⟨by omega,fun e => (e adj).elim⟩

theorem apart (a : Witness o R d i x) (b : Witness o R d j y)
    (ne : i ≠ j) (hr : 0 ≤ R) :
    R-240*d ≤ gauge (x-y) ∧ (¬ NextRay i j → 2*R-240*d ≤ gauge (x-y)) := by
  have q := (a.detour b ne x).2
  have t : gauge (x-x) = 0 := by simp [gauge]
  obtain ⟨u,hu,v,hv,pi,pj,l⟩ := detour_table i j ne
  have hx := a.high hu pi y
  have hy := axes_bound hu (y - (o + rayPoint j R))
  rw [proj_sub,proj_add,proj_scale] at hy
  rw [proj_sub] at hx
  unfold Witness at b
  have nonpos : proj u (vec j) ≤ 0 := by
    have bd : proj (u+v) (vec j) ≤ 1 := by
      rcases l with eq|m
      · rw [eq]; simp [proj]
      exact (axes_bound m.2 _).trans (gauge_dir (normal_step j).1)
    rw [proj_left,pj] at bd
    omega
  have := mul_nonpos_of_nonneg_of_nonpos hr nonpos
  exact ⟨by omega,fun e => by have := q e; omega⟩

end Witness
end TriAPX
