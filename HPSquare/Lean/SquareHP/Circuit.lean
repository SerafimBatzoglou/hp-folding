module

public import SquareHP.Prefix
public import SquareHP.Minority

/-! Integer winding of a backbone interval closed by a single contact. -/
@[expose] public section
namespace SquareHP.Fold
open Flux

variable {w : Word} (f : Fold w) {i j r t : Idx w}

/-- Traverse from i to j along the word and close by the edge j to i.
    The order may be reversed. -/
def winding (i j : Idx w) (z : Site) : ℤ :=
  f.paint j.val z - f.paint i.val z + edge (f.pos j) (f.pos i) z

theorem winding_jump (contact : j ∈ f.mates i) {x y : Site} (test : Adj x y) :
    jump (f.winding i j) x y = f.flow j.val x y - f.flow i.val x y +
      toll (f.pos j) (f.pos i) x y := by
  have u := f.jump_paint i.isLt test
  have v := f.jump_paint j.isLt test
  have z := jump_edge (adj_symm (f.mem_mates.mp contact).2.2) test
  rw [f.at_index] at u v
  unfold jump at u v z ⊢
  unfold winding
  omega

theorem winding_along (contact : j ∈ f.mates i) (a : r.val+1 = t.val) :
    jump (f.winding i j) (f.pos r) (f.pos t) =
      (if r.val < j.val then 1 else 0) - (if r.val < i.val then 1 else 0) := by
  have n := (f.mem_mates.mp contact).2.1
  have n₁ : ¬(f.pos j = f.pos r ∧ f.pos i = f.pos t) := by
    rintro ⟨x,y⟩
    exact n (.inr (by rw [f.unique x, f.unique y]; exact a))
  have n₂ : ¬(f.pos i = f.pos r ∧ f.pos j = f.pos t) := by
    rintro ⟨x,y⟩
    exact n (.inl (by rw [f.unique x, f.unique y]; exact a))
  rw [f.winding_jump contact (f.step r t a), f.flow_forward j r t a,
      f.flow_forward i r t a, toll, ite_eq_right n₁, ite_eq_right n₂]
  simp

theorem winding_forward (contact : j ∈ f.mates i) (ord : i.val < j.val)
    (a : r.val+1 = t.val) : jump (f.winding i j) (f.pos r) (f.pos t) =
      if i.val ≤ r.val ∧ r.val < j.val then 1 else 0 := by
  rw [f.winding_along contact a]
  split_ifs <;> omega

theorem winding_off (contact : j ∈ f.mates i) {z : Site}
    (test : Adj (f.pos r) z) (free : f.FreeEdge r z) :
    jump (f.winding i j) (f.pos r) z = toll (f.pos j) (f.pos i) (f.pos r) z := by
  rw [f.winding_jump contact test, f.flow_free j r free, f.flow_free i r free]
  simp

theorem winding_chord (contact : j ∈ f.mates i) :
    jump (f.winding i j) (f.pos i) (f.pos j) = -1 := by
  have a := (f.mem_mates.mp contact).2.2
  have ne : f.pos j ≠ f.pos i := by
    intro e
    rw [Adj,e,sub_self] at a
    exact (by decide : (0 : Site) ∉ dirs) a
  rw [f.winding_off contact a (f.mate_free contact)]
  simp [toll,ne]

theorem winding_other (contact : j ∈ f.mates i) (ri : r ≠ i) (rj : r ≠ j)
    {z : Site} (test : Adj (f.pos r) z) (free : f.FreeEdge r z) :
    jump (f.winding i j) (f.pos r) z = 0 := by
  rw [f.winding_off contact test free]
  simp [toll,f.unique.eq_iff,Ne.symm ri,Ne.symm rj]

end SquareHP.Fold
