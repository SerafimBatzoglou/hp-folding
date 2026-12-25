module

public import SquareHP.WallTour

/-! A wall clock assigns one visit time to each ideal corner, with
    estimates measured from both marked endpoints. -/
@[expose] public section
namespace SquareHP

structure WallClock (D : Box) (z d : ℤ) (p q : Site) (t : Signs → ℤ) : Prop where
  pos : 0 < d
  wide : 400*d ≤ z
  times : ∀ s, 0 ≤ t s ∧ t s ≤ 4*z+2*d
  fromStart : ∀ s, Box.dist p (D.ideal z s) ≤ t s + 4*d
  fromEnd : ∀ s, Box.dist p (D.ideal z s) ≤ 4*z+6*d-t s
  fromMark : ∀ s, Box.dist q (D.ideal z s) ≤ max (z+d-t s) (t s-z) + 4*d
  apart : ∀ s u, Box.dist (D.ideal z s) (D.ideal z u) ≤
    max (t s-t u) (t u-t s) + 8*d

namespace Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)
  {D : Box} {z d e : ℤ} {m : ℕ}

theorem clock (R : C.Room D m z e) (G : Scan.Budget C.value C.contour D d)
    (F : D.Filled C.region z d) (wide : 400*d ≤ z) (err : e ≤ d)
    (mark : z ≤ (C.length C.h:ℤ) ∧ (C.length C.h:ℤ) ≤ z+d) :
    ∃ t, WallClock D z d (f.pos (C.p C.h).val) (f.pos (C.q C.h).val) t := by
  obtain ⟨v,W,M⟩ := C.tour
  have pick (a : Signs) :
      ∃ i, i ≤ C.perimeter ∧ Box.dist (v i) (D.ideal z a) ≤ 4*d := by
    obtain ⟨x,h,r⟩ := C.representative G F a
    obtain ⟨i,u,b⟩ := W.hits x h
    exact ⟨i,u,by rwa [b]⟩
  choose i inside near using pick
  have high := R.high
  have le : C.length C.h ≤ C.perimeter := by unfold perimeter; omega
  refine ⟨fun a => i a,G.pos,wide,?_,?_,?_,?_,?_⟩
  · intro a
    have := inside a
    omega
  · intro a
    exact (Box.triangle _ (v (i a)) _).trans (add_le_add (W.from_zero (inside a)) (near a))
  · intro a
    apply (Box.triangle _ (v (i a)) _).trans
    have := W.from_end (inside a)
    have := near a
    omega
  · intro a
    rw [← M]
    apply (Box.triangle _ (v (i a)) _).trans
    have := W.away le (inside a)
    have := near a
    omega
  · intro a b
    apply (Box.triangle _ (v (i a)) _).trans
    rw [Box.dist_comm (D.ideal z a)]
    have := Box.triangle (v (i a)) (v (i b)) (D.ideal z b)
    have := W.away (inside a) (inside b)
    have := near a
    have := near b
    omega

end Rails.Size.Program.Cell
end SquareHP
