module

public import CubicHP.Board

/-! One interval, including both reversals. The low and high turns
    either become end caps or participate in adjacent switch gates. -/
@[expose] public section
namespace CubicHP.Build

structure Installed (b : Rail) (x : ℤ) (r u : Crew)
    (a d n s : List ℕ) (p : Trio) : Prop where
  perm : u.arms.Perm r.arms
  ab : Trace p.ab (core a) (x,r.ab) (finish x n,u.ab)
  bc : Trace p.bc (core d) (x,r.bc) (finish x n,u.bc)
  ac : Trace p.ac (core s) (x,r.enter) (finish x n,u.leave)
  cover : p.total = bag (low x b r.leave) + r.board b x n + bag (high (finish x n) u.enter b)

namespace Crew
variable (r : Crew) (b : Rail) (x : ℤ) (l : List ℕ)

def interval : Trio where
  ab := bar x r.ab (core l)
  bc := bar x r.bc (core l)
  ac := bar x r.enter (core l) ++ high (finish x l) r.enter b ++
    ((bar x b (core l)).reverse ++ low x b r.leave ++ bar x r.leave (core l))

theorem interval_ok (fit : r.Fits b) (plain : Plain l) :
    Installed b x r r l l l (passes l) (r.interval b x l) := by
  refine ⟨List.Perm.refl _,bar_core _ _ _,bar_core _ _ _,?_,?_⟩
  · have center := (bar_core x b l).rev
    rw [core_reverse plain] at center
    have ret := center.fuse (low_connect x (b := b) (a := r.leave) (fit _ (by simp [arms])))
      (bar_core x r.leave l)
    have run := (bar_core x r.enter l).fuse (high_connect _ (c := r.enter) (b := b)
      (adj_symm (fit _ (by simp [arms])))) ret
    simpa only [interval,passes,List.append_assoc,List.singleton_append,List.cons_append,List.nil_append] using run
  · simp only [interval,Trio.total,board,fleet_eq,bag_append,bag_rev]
    ac_rfl

end Crew
end CubicHP.Build
