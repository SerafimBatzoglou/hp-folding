module

public import CubicHP.Straight

/-! Section 1.4. Classify the column behind an exposed terminal and
    transport the classification to every adjacent transverse lane. -/
@[expose] public section
namespace CubicHP

theorem Across.neg {n t : Site} (a : Across n t) : Across (-n) t :=
  ⟨a.unit,a.opp,by rw [neg_neg]; exact a.ne⟩

namespace Fold
variable {w : Word} {f : Fold w} {x n v t : Site} {i j : Idx w}

def Two (f : Fold w) (x n : Site) := f.Face x n ∧ f.Face (x + -n) (-n)

def Three (f : Fold w) (x n : Site) :=
  f.Face x n ∧ f.Occupied (x + -n) ∧ f.Face (x + -n + -n) (-n)

theorem Two.not_three (d : f.Two x n) (q : f.Three x n) : False := d.2.gap q.2.2.occ

theorem Face.inner (a : f.Face x n) (s : Syntax w) (cl : f.Clean 0 x) :
    f.Occupied (x + -n) :=
  a.other s (cl.here a.occ) (dir_neg a.unit) (dir_ne_neg a.unit).symm

/-- On the second plane only the inward direction can be exposed. -/
theorem Face.inner_normal (a : f.Face x n) (s : Syntax w) (cl : f.Clean 3 x)
    (b : f.Face (x + -n) v) : v = -n := by
  have ne : n ≠ v := by
    intro e
    apply b.gap
    rw [← e,neg_add_cancel_right]
    exact a.occ
  by_contra h
  have tr : Across v n := ⟨a.unit,ne,fun e => h (by rw [e,neg_neg])⟩
  have p := b.shift s (cl.move (dir_neg a.unit)) tr
  rw [neg_add_cancel_right] at p
  exact ne (a.unique p s (cl.here a.occ))

theorem Capped.second {w : Word} (c : Capped w) {i j : Idx w}
    (hi : i ∈ hs w) (a : Along i j) : ∃ k, Along i k ∧ k ≠ j := by
  obtain ⟨l,r,li,ir⟩ := c.neighbors hi
  by_cases e : j = l
  · subst j
    exact ⟨r,Or.inl ir,by intro h; subst r; omega⟩
  · exact ⟨l,Or.inr li,Ne.symm e⟩

theorem Face.inner_middle (a : f.Face x n) (s : Syntax w) (cl : f.Clean 4 x)
    (ej : f.pos j = x + -n) (next : f.Occupied (x + -n + -n)) : Middle j := by
  have hj := a.inner s cl.weaken
  rw [← ej,occupied_pos] at hj
  rcases terminal_or_middle hj with term|m
  · obtain ⟨v,b⟩ := terminal_face f term
    rw [ej] at b
    have eq := a.inner_normal s cl.weaken b
    subst v
    exact False.elim (b.gap next)
  · exact m

/-- Every exposed column has thickness exactly two or three. -/
theorem Face.slab (a : f.Face x n) (s : Syntax w) (cl : f.Clean 4 x) :
    f.Two x n ∨ f.Three x n := by
  have o := a.inner s cl.weaken
  by_cases b : f.Occupied (x + -n + -n)
  · right
    refine ⟨a,o,?_⟩
    obtain ⟨i,_,ei⟩ := a.occ
    obtain ⟨j,_,ej⟩ := o
    have m := a.inner_middle s cl ej b
    have c : f.Clean 3 (f.pos j) := by rw [ej]; exact cl.move (dir_neg a.unit)
    have ai : f.Face (f.pos i) n := by rw [ei]; exact a
    have e : f.pos i = f.pos j + n := by rw [ei,ej,neg_add_cancel_right]
    have ji := middle_bond s m c ai e
    obtain ⟨k,jk,ne⟩ := Capped.second s.capped m.1 ji
    have u := middle_straight s m c ji jk ne
    rw [e,add_sub_cancel_left] at u
    have q := radial s m c jk
    have ek : f.pos k = f.pos j + -n := by rw [← u, add_sub_cancel]
    rw [u,ek,ej] at q
    exact q
  · exact Or.inl ⟨a,o,dir_neg a.unit,b⟩

theorem Two.shift (d : f.Two x n) (s : Syntax w) (cl : f.Clean 3 x)
    (tr : Across n t) : f.Two (x+t) n := by
  have q := d.2.shift s (cl.move (dir_neg d.1.unit)) tr.neg
  rw [add_right_comm x (-n) t] at q
  exact ⟨d.1.shift s cl.weaken tr,q⟩

theorem Three.shift (q : f.Three x n) (s : Syntax w) (cl : f.Clean 4 x)
    (tr : Across n t) : f.Three (x+t) n := by
  have u := dir_neg q.1.unit
  have c : f.Clean 3 (x + -n) := cl.move u
  have a := q.1.shift s cl.weaken tr
  have b := q.2.2.shift s (c.move u) tr.neg
  rw [add_right_comm (x + -n) (-n) t, add_right_comm x (-n) t] at b
  exact ⟨a,a.inner s (cl.move tr.unit),b⟩

end Fold
end CubicHP
