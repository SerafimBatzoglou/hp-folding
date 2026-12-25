module

public import SquareHP.TimedWalk
public import SquareHP.Bearing

/-! Record the time of the far bracket on the upper boundary arc.
    For the wall, this is the bridge on row 2. -/
@[expose] public section
namespace SquareHP

namespace Rails.Size.Program.Cell
variable {s : Size} {B : s.Program} {f : Fold B.schedule.tape.word} (C : B.Cell f)

theorem tour :
    ∃ v, TimedWalk (f.pos (C.p C.h).val) (f.pos (C.p C.h).val) C.perimeter C.rim v ∧
      v (C.length C.h) = f.pos (C.q C.h).val := by
  have le : C.l ≤ C.h := by have := C.tall; omega
  have top := (f.travel_arc (C.q C.h) (C.p C.h)).reverse
  rw [spacing_comm] at top
  have rest := (((f.travel_rail le C.pair.second).reverse.join
    (f.travel_arc (C.p C.l) (C.q C.l)).reverse).join (f.travel_rail le C.pair.first))
  obtain ⟨_,u⟩ := top.timed
  obtain ⟨_,w⟩ := rest.timed
  obtain ⟨v,m,p⟩ := u.concat w
  refine ⟨v,?_,p⟩
  have len : C.perimeter = spacing (C.p C.h) (C.q C.h) +
      (C.h-C.l + spacing (C.p C.l) (C.q C.l) + (C.h-C.l)) := by
    unfold perimeter length
    omega
  have eq : C.rim = f.arc (C.q C.h) (C.p C.h) ∪
      (f.rail C.q C.l C.h ∪ f.arc (C.p C.l) (C.q C.l) ∪ f.rail C.p C.l C.h) := by
    unfold rim Fold.boundary
    ac_rfl
  rwa [len,eq]

end Rails.Size.Program.Cell

namespace TimedWalk
variable {p : Site} {n i j : ℕ} {T : Finset Site} {v : ℕ → Site} (W : TimedWalk p p n T v)
include W

theorem from_zero (h : i ≤ n) : Box.dist p (v i) ≤ (i:ℤ) := by
  simpa only [W.start,Nat.cast_zero,sub_zero] using W.bound (Nat.zero_le _) h

theorem from_end (h : i ≤ n) : Box.dist p (v i) ≤ (n:ℤ)-i := by
  rw [Box.dist_comm]
  simpa only [W.stop] using W.bound h le_rfl

theorem away (u : i ≤ n) (w : j ≤ n) :
    Box.dist (v i) (v j) ≤ max ((i:ℤ)-j) ((j:ℤ)-i) := by
  rcases le_total i j with e|e
  · exact (W.bound e w).trans (le_max_right _ _)
  · rw [Box.dist_comm]
    exact (W.bound e u).trans (le_max_left _ _)

end TimedWalk
end SquareHP
