module

public import HP3D.StripClaim

/-! Reduce every one-H bridge payment to four constant-position tests. On a widening bridge the last position can depend on whether there are exactly two interior sites. -/
@[expose] public section
namespace HP3D.Profile.Runs.Strip
open Finset Filter Topology
open scoped Classical
open Grid Lower FccHP Returns.Layout Tiles


namespace Detour
namespace Panel

def bonus (p q : Panel) (i j : Bool) :=
  if i then
    if j then 0 else min (p.reward q 1 false) (p.reward q 2 false)
  else if j then p.reward q 1 true else p.reward q 0 true

variable {p q : Panel} {z t r : ℕ}

theorem first_constant (h : 0<t) : p.reward q t true = p.reward q 1 true := by
  simp [reward,position,here,Bend.firstAt,h.ne']

theorem last_constant (h : 2≤t) : p.reward q t false = p.reward q 2 false := by
  simp [reward,position,here,Bend.lastAt,show t≠1 by omega,show t≠0 by omega]

theorem Connect.pair (a : p.ready) (b : q.ready) (h : Bend.allowed p.y q.x)
    (e : r ≤ p.across q + p.bonus q (decide (0<z)) (decide (0<t))) :
    Connect p q [z,t] r := by
  have pos : 0<p.n := by
    simp only [ready,ok,Bool.and_eq_true,decide_eq_true_eq] at a
    exact a.1.1.1.1.1.2
  cases z with
  | zero =>
    apply Connect.first pos h
    by_cases g : 0<t
    · rw [first_constant g]
      simpa [bonus,g] using e
    rw [show t=0 by omega] at e ⊢
    exact e
  | succ z =>
    cases t with
    | zero =>
      apply Connect.last pos h
      simp only [bonus,Nat.succ_pos,decide_true,lt_self_iff_false,decide_false,
        ite_true,Bool.false_eq_true,ite_false] at e
      cases z with
      | zero => exact e.trans (Nat.add_le_add_left (min_le_left ..) _)
      | succ z =>
        rw [last_constant (by omega)]
        exact e.trans (Nat.add_le_add_left (min_le_right ..) _)
    | succ t =>
      apply Connect.basic a b h (by simp) (fun _ => le_trans
        (by simp : 2 ≤ [z+1,t+1].length) (Sweep.span_le _))
      simp [bonus] at e
      exact e.trans (Nat.le_add_right ..)

end Panel
end Detour

end HP3D.Profile.Runs.Strip
