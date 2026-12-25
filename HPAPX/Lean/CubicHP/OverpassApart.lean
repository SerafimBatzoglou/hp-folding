module

public import CubicHP.Overpass

/-! An intersection above the shelf would force the two private
    crossing coordinates to coincide. -/
@[expose] public section
namespace CubicHP.Build

namespace Arm
variable {r l v w : Arm} {a b : Cell}
theorem split_bridge (h : a ∈ r.bridge l) :
    a ∈ r.path ∨ a ∈ r.span l ∨ a ∈ l.path := by
  simpa only [bridge,List.mem_append,List.mem_reverse,or_assoc] using h

theorem Pair.above (p : r.Pair l) (h : a ∈ r.bridge l)
    (high : r.shelf < a.2.2.1) : a.2.2.2 = r.z := by
  rcases split_bridge h with m|m|m
  · exact (p.out.above m high).2
  · rw [(Pair.on_span m).2.2]
  · exact (p.inn.above m (p.shelf.symm ▸ high)).2.trans p.z

theorem Pair.apart (p : r.Pair l) (q : v.Pair w) (out : r.Ordered v)
    (inn : l.Ordered w) (s : r.shelf = v.shelf) (z : r.z ≠ v.z)
    (h : a ∈ r.bridge l) (k : b ∈ v.bridge w) : a.2 ≠ b.2 := by
  intro e
  have low : a.2.2.1 ≤ r.shelf := by
    by_contra! high
    exact z ((p.above h high).symm.trans (by rw [e]; exact q.above k (by rwa [← e,← s])))
  have m : a ∈ r.path ∨ a ∈ l.path := by
    rcases split_bridge h with u|u|u
    · exact .inl u
    · rw [(Pair.on_span u).2.2] at low
      exact False.elim (not_lt_of_ge low p.out.high)
    · exact .inr u
  have n : b ∈ v.path ∨ b ∈ w.path := by
    rcases split_bridge k with u|u|u
    · exact .inl u
    · rw [e,s,(Pair.on_span u).2.2] at low
      exact False.elim (not_lt_of_ge low q.out.high)
    · exact .inr u
  rcases m with i|i <;> rcases n with j|j
  · exact out.apart p.out q.out i j e
  · exact opposite p.out q.inn (by simp [p.pos,q.neg]) i j e
  · exact opposite p.inn q.out (by simp [p.neg,q.pos]) i j e
  · exact inn.apart p.inn q.inn i j e

end Arm

end CubicHP.Build
