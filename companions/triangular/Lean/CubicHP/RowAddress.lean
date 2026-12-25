module

public import CubicHP.Sheet

/-! Recover a logical level from just the expanded index of its return.
    This works at either turn and when the two turns are consecutive. -/
@[expose] public section
namespace CubicHP.Row
variable {gs hs : List Gate} {ds : List ℕ} {B D : ℕ}

variable (z : Row B gs ds)

def left := z.s.l.take z.a
def right := z.s.l.drop z.a

theorem cut : z.left ++ z.right = z.s.l := List.take_append_drop ..

theorem left_length : z.left.length = z.a := List.length_take_of_le z.le

theorem right_length : z.right.length = z.s.l.length - z.a := List.length_drop

theorem left_plain : Plain z.left := z.s.plain.take _

theorem right_plain : Plain z.right :=
  fun x hx => z.s.plain x (List.mem_of_mem_drop hx)

def previous := z.s.u ++ z.s.l ++ [1] ++ z.right.reverse
def following := z.left.reverse ++ 1::(z.s.l ++ z.s.v)

theorem split_return : ds = z.previous ++ z.following := by
  refine z.s.full.trans ?_
  have e := congrArg List.reverse z.cut
  rw [List.reverse_append] at e
  simp only [previous,following,passes,← e,List.append_assoc,List.nil_append,List.cons_append]

theorem previous_length : z.previous.length = z.back := by
  simp only [previous,List.length_append,List.length_reverse,right_length,List.length_cons,
    List.length_nil,back]
  have := z.le
  omega

/-- Even the unexpanded schedules and interval bounds may differ. The
    relative letter occurrence on one strand fixes its logical level. -/
theorem same_passes (y : Row D hs ds) (h : z.back = y.back) :
    z.level = y.level ∧ z.first = y.first ∧ z.third = y.third := by
  obtain ⟨l,r⟩ := List.append_inj (z.split_return.symm.trans y.split_return)
    (z.previous_length.trans (h.trans y.previous_length.symm))
  have e := congrArg List.reverse l
  simp only [previous,List.reverse_append,List.reverse_reverse,List.reverse_cons,
    List.append_assoc,List.singleton_append] at e
  have d := congrArg List.length (first_one z.right_plain y.right_plain e).1
  have a := congrArg List.length (first_one z.left_plain.rev y.left_plain.rev r).1
  rw [right_length,right_length] at d
  rw [List.length_reverse,List.length_reverse,left_length,left_length] at a
  unfold back at h
  unfold level first third
  have := z.le
  have := y.le
  have := z.s.count
  have := y.s.count
  omega

theorem same_level (y : Row D hs ds) (h : z.back = y.back) : z.level = y.level :=
  (z.same_passes y h).1

end CubicHP.Row
