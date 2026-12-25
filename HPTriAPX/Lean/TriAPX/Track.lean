module
public import TriAPX.Interior

/-! Local tracking by intersecting metric balls around the two
endpoints of a near-geodesic side. -/
@[expose] public section
namespace TriAPX

def scaleSite (r : ℤ) (v : Site) : Site := (r*v.1,r*v.2)

theorem along_unit {z v : Site} {R d t : ℤ} (step : v ∈ dirs)
    (hd : 0 ≤ d) (lo : gauge z ≤ t+120*d)
    (hi : gauge (z - scaleSite R v) ≤ R+1321*d-t) :
    gauge (z - scaleSite t v) ≤ 1441*d := by
  rw [gauge_le] at lo hi ⊢
  simp only [dirs,Finset.mem_insert,Finset.mem_singleton] at step
  rcases step with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [scaleSite,Prod.fst_sub,Prod.snd_sub] at hi ⊢ <;> omega

theorem ray_diff (i j : Ray) (R : ℤ) :
    rayPoint j R - rayPoint i R = scaleSite R (vec j - vec i) := by
  simp only [rayPoint,scaleSite,Prod.ext_iff,Prod.fst_sub,Prod.snd_sub,mul_sub,and_self]

theorem side_dir : ∀ i j : Ray, NextRay i j → vec j - vec i ∈ dirs := by decide +kernel

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

noncomputable def start (i : Ray) := C.center R + rayPoint (W.dir i) R

def side (i : Ray) := vec (W.dir (i+1)) - vec (W.dir i)

noncomputable def ideal (i : Ray) (t : ℤ) := W.start i + scaleSite t (W.side i)

theorem ideal_end (i : Ray) : W.ideal i R = W.start (i+1) := by
  rw [ideal,side,←ray_diff,start,start,add_assoc,add_sub_cancel]

theorem track (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (i : Ray) (z : Site) (t : ℤ)
    (l : gauge (z-C.p (W.time i)) ≤ t)
    (r : gauge (z-C.p (W.time (i+1))) ≤ W.gap i-t) :
    gauge (z-W.ideal i t) ≤ 1441*d := by
  have a : gauge (C.p (W.time i)-W.start i) ≤ 120*d := W.point i
  have b : gauge (C.p (W.time (i+1))-W.start (i+1)) ≤ 120*d := W.point (i+1)
  have := s.sizes
  have g := W.upper (by omega) per i
  have h := gauge_triangle z (C.p (W.time i)) (W.start i)
  have k := gauge_triangle z (C.p (W.time (i+1))) (W.start (i+1))
  rw [ideal,sub_add_eq_sub_sub]
  refine along_unit (R := R) (side_dir _ _ (W.neighbors s per i)) s.positive.le (by omega) ?_
  rw [←sub_add_eq_sub_sub,←ideal,W.ideal_end]
  omega

end Stops
end TriAPX
