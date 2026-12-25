module
public import TriAPX.Track

/-! Periodic unit-speed traversal of the ideal hexagon, at integer
times including negative phases. -/
@[expose] public section
namespace TriAPX

def slot (n : ℤ) : Ray := ⟨(n%6).toNat,by omega⟩

theorem slot_next (n : ℤ) : slot (n+1) = slot n + 1 := by
  have e : ((n%6)+1)%6 = (n+1)%6 := Int.emod_add_emod n 6 1
  rw [Fin.ext_iff,Fin.val_add_one]
  unfold slot
  split <;> rename_i h <;> simp [Fin.ext_iff] at h ⊢ <;> omega

theorem slot_cast (i : Ray) : slot i.val = i := by
  simp only [slot,Fin.ext_iff]
  omega

theorem slot_period (n : ℤ) : slot (n+6) = slot n := by
  simp only [slot,Fin.ext_iff]
  omega

theorem scale_step (v : Site) (t : ℤ) : scaleSite (t+1) v = scaleSite t v + v := by
  simp [scaleSite,Prod.ext_iff,add_mul]

namespace Stops
variable {C : Circuit} {E R d : ℤ} (W : Stops C R d)

noncomputable def clock (t : ℤ) := W.ideal (slot (t/R)) (t%R)

theorem clock_at (k : ℤ) {t : ℤ} (a : 0 ≤ t) (b : t < R) :
    W.clock (k*R+t) = W.ideal (slot k) t := by
  rw [clock,Int.mul_add_ediv_right _ _ (by omega),Int.ediv_eq_zero_of_lt a b,
    Int.mul_add_emod_self_right,Int.emod_eq_of_lt a b,add_zero]

theorem ideal_start (i : Ray) : W.ideal i 0 = W.start i := by
  simp [ideal,scaleSite,Prod.ext_iff]

theorem closed_clock (hr : 0 < R) (t : ℤ) : W.clock (t+6*R) = W.clock t := by
  rw [clock,clock,Int.add_mul_ediv_right _ _ hr.ne',Int.add_mul_emod_self_right,slot_period]

theorem clock_on (hr : 0 < R) (k : ℤ) {t : ℤ} (a : 0 ≤ t) (b : t ≤ R) :
    W.clock (k*R+t) = W.ideal (slot k) t := by
  rcases b.eq_or_lt with rfl|l
  · rw [show k*t+t = (k+1)*t+0 by ring,W.clock_at _ (le_refl _) hr,slot_next,
      W.ideal_start,W.ideal_end]
  exact W.clock_at k a l

theorem clock_step (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (t : ℤ) : Adj (W.clock t) (W.clock (t+1)) := by
  have := s.sizes
  have r : 0 < R := by omega
  have a := Int.emod_nonneg t r.ne'
  have b := Int.emod_lt_of_pos t r
  have q := W.clock_on r (t/R) (show 0 ≤ t%R+1 by omega) (by omega)
  rw [←add_assoc,Int.ediv_mul_add_emod] at q
  rw [q,clock,ideal,ideal,scale_step,←add_assoc,Adj,add_sub_cancel_left]
  exact side_dir _ _ (W.neighbors s per _)

theorem clock_forward (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    (x y : ℤ) (le : x ≤ y) : gauge (W.clock y - W.clock x) ≤ y-x := by
  by_cases eq : x = y
  · rw [eq]; simp [gauge]
  have a := clock_forward s per x (y-1) (by omega)
  have b := gauge_dir (W.clock_step s per (y-1))
  rw [sub_add_cancel] at b
  have := gauge_triangle (W.clock y) (W.clock (y-1)) (W.clock x)
  omega
termination_by (y-x).toNat
decreasing_by omega

theorem clock_close (s : Scale E R d) (per : (C.len : ℤ) ≤ 6*R+E)
    {x y r : ℤ} (h : near x y r) : gauge (W.clock x-W.clock y) ≤ r := by
  unfold near at h
  rcases le_total x y with q|q
  · rw [gauge_flip]
    have := W.clock_forward s per _ _ q
    omega
  have := W.clock_forward s per _ _ q
  omega

end Stops
end TriAPX
