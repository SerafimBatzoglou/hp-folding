module

public import SquareHP.Chart

/-! Place the two endpoints of a marked arc in standard coordinates.
    Reversing the order makes the distance to the first corner at most
    half the side. The filled wall remains below the horizontal axis. -/
@[expose] public section
namespace SquareHP.Wall

def pick {α : Type} (r : Bool) (p q : α) : α := if r then q else p

def Core (z d : ℤ) (x : Site) :=
  4*d ≤ x.1 ∧ x.1 ≤ z-4*d ∧ 4*d-z ≤ x.2 ∧ x.2 ≤ -4*d

structure Placed (A : Chart) (T : Set Site) (z d l : ℤ) (p q : Site) : Prop where
  range : 0 ≤ l ∧ 2*l ≤ z
  start : Box.dist (A.map p) (0,-l) ≤ 22*d
  stop : Box.dist (A.map q) (z-l,0) ≤ 22*d
  inner : ∀ x, Core z d (A.map x) → x ∈ T

namespace Pair
variable {D : Box} {z d l : ℤ} {s : Signs} {b : Bool} {p q : Site} {T : Set Site}
  (R : Pair D z d p q s b l)
include R

theorem reverse : Pair D z d q p s (!b) (z-l) := by
  have e := R.range
  exact ⟨by omega,R.q0,by simpa using R.q1,by simpa using R.p0,R.p1⟩

theorem place (F : D.Filled T z d) (pos : 0 < d) (first : 2*l ≤ z) :
    Placed (view D z s b) T z d l p q := by
  let A := view D z s b
  have a := R.p0
  have c := R.p1
  have u := R.q0
  have v := R.q1
  rw [← A.dist,view_start] at a u
  rw [← A.dist,view_prev] at c
  rw [← A.dist,view_next] at v
  refine ⟨⟨R.range.1,first⟩,?_,?_,fun x h =>
    view_inside F s b h.1 h.2.1 h.2.2.1 h.2.2.2 pos⟩
  · change Box.dist (A.map p) _ ≤ _
    simp only [Box.dist] at a c ⊢
    omega
  · change Box.dist (A.map q) _ ≤ _
    simp only [Box.dist] at u v ⊢
    omega

end Pair
end SquareHP.Wall

namespace SquareHP.WallClock
open Wall
variable {D : Box} {z d : ℤ} {p q : Site} {t : Signs → ℤ} (W : WallClock D z d p q t)
include W

theorem place {T : Set Site} (F : D.Filled T z d) :
    ∃ A r l, Placed A T z d l (pick r p q) (pick r q p) := by
  obtain ⟨s,b,l,R⟩ := W.select
  by_cases k : 2*l ≤ z
  · exact ⟨_,false,l,R.place F W.pos k⟩
  · exact ⟨_,true,z-l,R.reverse.place F W.pos (by omega)⟩

end SquareHP.WallClock
