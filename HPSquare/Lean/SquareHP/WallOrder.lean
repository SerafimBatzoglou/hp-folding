module

public import SquareHP.WallClock

/-! Only three corner visits are needed to bound the two bracket sites.
    The two neighbors of the earliest visit are opposite each other. -/
@[expose] public section
namespace SquareHP
namespace Wall

def neighbor (s : Signs) (b : Bool) : Signs :=
  if b then (s.1,!s.2) else (!s.1,s.2)

theorem near_distance (D : Box) {z : ℤ} (pos : 0 ≤ z) (s : Signs) (b : Bool) :
    Box.dist (D.ideal z s) (D.ideal z (neighbor s b)) = z := by
  obtain ⟨x,y⟩ := s
  cases b <;> cases x <;> cases y <;>
    simp [Box.ideal,Box.dist,neighbor] <;> omega

theorem far_distance (D : Box) {z : ℤ} (pos : 0 ≤ z) (s : Signs) (b : Bool) :
    Box.dist (D.ideal z (neighbor s b)) (D.ideal z (neighbor s (!b))) = 2*z := by
  obtain ⟨x,y⟩ := s
  cases b <;> cases x <;> cases y <;>
    simp [Box.ideal,Box.dist,neighbor] <;> omega

structure Pair (D : Box) (z d : ℤ) (p q : Site) (s : Signs) (b : Bool) (l : ℤ) : Prop where
  range : 0 ≤ l ∧ l ≤ z
  p0 : Box.dist p (D.ideal z s) ≤ l+22*d
  p1 : Box.dist p (D.ideal z (neighbor s (!b))) ≤ z-l+22*d
  q0 : Box.dist q (D.ideal z s) ≤ z-l+22*d
  q1 : Box.dist q (D.ideal z (neighbor s b)) ≤ l+22*d

end Wall

namespace WallClock
open Wall
variable {D : Box} {z d : ℤ} {p q : Site} {t : Signs → ℤ} (T : WallClock D z d p q t)
include T

theorem wrap (s : Signs) (b : Bool) :
    t (neighbor s b) ≤ 3*z + 10*d + t s := by
  have pos := T.pos
  have wide := T.wide
  have g := Box.triangle (D.ideal z s) p (D.ideal z (neighbor s b))
  rw [near_distance _ (by omega),Box.dist_comm _ p] at g
  have := T.fromStart s
  have := T.fromEnd (neighbor s b)
  omega

theorem order (s : Signs) (b : Bool) (first : t s ≤ t (neighbor s b))
    (next : t (neighbor s b) ≤ t (neighbor s (!b))) :
    Pair D z d p q s b (min z (t s)) := by
  have pos := T.pos
  have wide := T.wide
  have u := T.apart s (neighbor s b)
  have v := T.apart (neighbor s b) (neighbor s (!b))
  rw [near_distance _ (by omega)] at u
  rw [far_distance _ (by omega)] at v
  have w := T.wrap s (!b)
  have a := T.times s
  have k := T.times (neighbor s (!b))
  constructor
  · omega
  · have := T.fromStart s
    omega
  · have := T.fromEnd (neighbor s (!b))
    omega
  · have := T.fromMark s
    omega
  · have := T.fromMark (neighbor s b)
    omega

theorem select : ∃ s b l, Pair D z d p q s b l := by
  obtain ⟨s,_,m⟩ := Finset.univ.exists_min_image t Finset.univ_nonempty
  rcases le_total (t (neighbor s false)) (t (neighbor s true)) with u|u
  · exact ⟨s,false,_,T.order s false (m _ (Finset.mem_univ _)) u⟩
  · exact ⟨s,true,_,T.order s true (m _ (Finset.mem_univ _)) u⟩

end WallClock
end SquareHP
