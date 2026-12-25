module

public import CubicHP.ExtraBend

/-! Start the translated climb with the step down from the center.
The final step beyond its last corner reaches a fresh anchor. -/
@[expose] public section
namespace CubicHP.Ratio.Single.Spare
open Weave

variable {u v : ℕ → ℕ} {n e i j : ℕ} (s : Spare n u v e) (a : u 0 = 2)
include s

theorem launch_peak : launch n e u v (peak n e v) = anchor false (high n e v) := by
  rw [launch,ite_eq_right (by have := s.advance; omega),ite_eq_right (by omega)]

omit s in
theorem launch_mid (l : 0 < i) (h : i < peak n e v) :
    launch n e u v i = translate (climb true (wrist n e u) (high n e v) (i-1)) := by
  rw [launch,ite_eq_right l.ne',ite_eq_left h]

include a

theorem launch_site (h : i ≤ peak n e v) :
    ∃ c k z, (0 < i → 0 < z) ∧ launch n e u v i = ray false c k z := by
  by_cases l : i = 0
  · subst i
    exact ⟨true,0,0,by omega,rfl⟩
  rcases h.eq_or_lt with rfl|t
  · exact ⟨false,_,1,fun _ => by decide,s.launch_peak⟩
  have m : i-1 ≤ wrist n e u (high n e v) := by have := s.wrist_last; omega
  obtain ⟨c,k,z,_,w,q⟩ := translated (s.startRun a) m
  exact ⟨c,k,z,fun _ => w,(launch_mid (u := u) (by omega) t).trans q⟩

theorem launch_zero (l : 0 < i) (h : i ≤ peak n e v) : launch n e u v i ≠ (0,0,0) := by
  obtain ⟨c,k,z,w,q⟩ := s.launch_site a h
  intro bad
  have r := congrArg Z (q.symm.trans bad)
  rw [ray_z] at r
  change -(z:ℤ) = 0 at r
  have := w l
  omega

theorem launch_end (l : 0 < i) (h : i < peak n e v) :
    launch n e u v i ≠ launch n e u v (peak n e v) := by
  rw [launch_mid l h,s.launch_peak]
  have m : i-1 ≤ wrist n e u (high n e v) := by have := s.wrist_last; omega
  obtain ⟨c,k,z,b,_,q⟩ := translated (s.startRun a) m
  rw [q]
  intro bad
  obtain ⟨_,rfl,y,_⟩ := ray_unique bad
  exact (b rfl).ne y

theorem launch_simple (l : i ≤ peak n e v) (h : j ≤ peak n e v)
    (e : launch n e u v i = launch n e u v j) : i = j := by
  by_cases u0 : i = 0
  · subst i
    by_contra! x
    exact s.launch_zero a (by omega) h e.symm
  by_cases v0 : j = 0
  · subst j
    exact False.elim (s.launch_zero a (by omega) l e)
  rcases l.eq_or_lt with rfl|p <;> rcases h.eq_or_lt with rfl|q
  · rfl
  · exact False.elim (s.launch_end a (by omega) q e.symm)
  · exact False.elim (s.launch_end a (by omega) p e)
  rw [launch_mid (by omega) p,launch_mid (by omega) q] at e
  have := s.wrist_last
  have := (s.startRun a).simple (i := i-1) (j := j-1) (by omega) (by omega) (translate_inj e)
  omega

theorem launch_step (h : i < peak n e v) :
    Adj (launch n e u v i) (launch n e u v (i+1)) := by
  have := s.advance
  have := s.wrist_last
  rcases Nat.eq_zero_or_pos i with rfl|p
  · rw [launch_mid (i := 0+1) (by decide) (by omega),Nat.add_sub_cancel,(s.startRun a).start_in]
    change Adj (0,0,0) (0,0,-1)
    decide
  rcases (show i+1 ≤ peak n e v from h).eq_or_lt with l|l
  · rw [launch_mid p h,l,s.launch_peak,show i-1 = wrist n e u (high n e v) by omega,
      (s.startRun a).at_anchor le_rfl,anchor,swap_corner]
    exact cross _ _ _
  rw [launch_mid p h,launch_mid (by omega) l,show i+1-1 = i-1+1 by omega]
  exact translate_adj ((s.startRun a).step (by omega))

theorem launch_anchor (l : i ≤ n) : launch n e u v (u i) = anchor false i := by
  have x := s.out.mono (Nat.zero_le _) l
  have := s.out.mono l le_rfl
  have := s.advance
  rw [launch_mid (by omega) (by omega)]
  have r := (s.startRun a).after_anchor (l.trans_lt s.reaches.1)
  rw [wrist,ite_eq_left l,show u i-2+1 = u i-1 by omega] at r
  rw [r,swap_anchor]
  rfl

theorem launch_extra : launch n e u v e = ray false true (n+1) 1 := by
  have := s.advance
  rw [launch_mid (by omega) this.2]
  have r := (s.startRun a).at_anchor (k := n+1) s.reaches.1
  rw [wrist,ite_eq_right (by omega),Nat.sub_self,Nat.mul_zero,Nat.add_zero] at r
  rw [r,anchor,swap_corner]

end CubicHP.Ratio.Single.Spare
