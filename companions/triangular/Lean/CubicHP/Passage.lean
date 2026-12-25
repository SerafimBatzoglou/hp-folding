module

public import CubicHP.Slab

/-! Identify the word bonds through the classified layers. -/
@[expose] public section
namespace CubicHP

variable {w : Word} {i j k : Idx w}

theorem Terminal.unique_H (t : Terminal i) (a : Along i j) (b : Along i k)
    (hj : j ∈ hs w) (hk : k ∈ hs w) : j = k := by
  obtain ⟨_,p,ip,hp⟩ := t
  have diff (q : Idx w) (hq : q ∈ hs w) : q.val ≠ p.val := by
    intro e
    obtain rfl := Fin.ext e
    rw [mem_hs,hp] at hq
    contradiction
  have d := diff j hj
  have e := diff k hk
  unfold Along at a b ip
  apply Fin.ext
  omega

namespace Fold

variable {f : Fold w} {n x : Site}

theorem Two.reverse (d : f.Two x n) : f.Two (x + -n) (-n) := by
  refine ⟨d.2,?_⟩
  rw [neg_neg,neg_add_cancel_right]
  exact d.1

theorem Three.reverse (q : f.Three x n) : f.Three (x + -n + -n) (-n) := by
  refine ⟨q.2.2,?_⟩
  rw [neg_neg,neg_add_cancel_right,neg_add_cancel_right]
  exact ⟨q.2.1,q.1⟩

/-- The H bond of a two-layer terminal either crosses in this lane, or
    pairs with a terminal on the same face in a transverse lane. -/
theorem Two.passage (d : f.Two (f.pos i) n) (s : Syntax w)
    (cl : f.Clean 3 (f.pos i)) (a : Along i j) (hj : j ∈ hs w) :
    (f.pos j = f.pos i + -n ∧ f.Two (f.pos j) (-n)) ∨
    ∃ t, Across n t ∧ f.pos j = f.pos i + t ∧ f.Two (f.pos j) n := by
  let t := f.pos j - f.pos i
  have ht : t ∈ dirs := f.adj_of_along a
  have e : f.pos j = f.pos i + t := (add_sub_cancel _ _).symm
  have ne : t ≠ n := by
    intro eq
    apply d.1.gap
    rw [← eq,← e,occupied_pos]
    exact hj
  by_cases h : t = -n
  · rw [h] at e
    exact Or.inl ⟨e,by rw [e]; exact d.reverse⟩
  · have tr : Across n t := ⟨ht,ne,h⟩
    exact Or.inr ⟨t,tr,e,by rw [e]; exact d.shift s cl tr⟩

/-- A double layer consists entirely of HH runs, with both ends exposed. -/
theorem Two.dimer (d : f.Two (f.pos i) n) (s : Syntax w)
    (cl : f.Clean 3 (f.pos i)) :
    Terminal i ∧ ∃ j, Along i j ∧ Terminal j := by
  refine ⟨d.1.terminal s (cl.here d.1.occ),?_⟩
  obtain ⟨j,hj,a⟩ := s.has_H (occupied_pos.mp d.1.occ)
  have c : f.Clean 0 (f.pos j) := cl.at_adj (f.adj_of_along a)
  have sat := c.here (occupied_pos.mpr hj)
  refine ⟨j,a,?_⟩
  rcases d.passage s cl a hj with ⟨_,p⟩ | ⟨_,_,_,p⟩
  · exact p.1.terminal s sat
  · exact p.1.terminal s sat

/-- All three sites of the column, in order, are one covalent HHH run. -/
theorem Three.triple (q : f.Three (f.pos i) n) (s : Syntax w)
    (cl : f.Clean 4 (f.pos i)) :
    Terminal i ∧ ∃ j k, Along i j ∧ Along j k ∧ i ≠ k ∧
      Middle j ∧ Terminal k ∧ f.pos j = f.pos i + -n ∧ f.pos k = f.pos j + -n := by
  obtain ⟨j,_,ej⟩ := q.2.1
  have m := q.1.inner_middle s cl ej q.2.2.occ
  have c : f.Clean 3 (f.pos j) := by rw [ej]; exact cl.move (dir_neg q.1.unit)
  have e : f.pos i = f.pos j + n := by rw [ej,neg_add_cancel_right]
  have ji := middle_bond s m c q.1 e
  obtain ⟨k,jk,ne⟩ := Capped.second s.capped m.1 ji
  have u := middle_straight s m c ji jk ne
  rw [e,add_sub_cancel_left] at u
  exact ⟨q.1.terminal s (cl.here q.1.occ),j,k,along_symm ji,jk,ne.symm,
    m,s.next_terminal m jk,ej,by rw [← u, add_sub_cancel]⟩

end Fold
end CubicHP
