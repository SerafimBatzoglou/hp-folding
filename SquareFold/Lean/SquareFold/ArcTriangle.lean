module

public import Mathlib.Data.Nat.Basic

/-! Three occupied X bins share the same three gaps between their
labels. Separate pair bounds alone would lose this information. -/
@[expose] public section
namespace SquareFold.Swing

structure TestPair (H x y u v : ℕ) : Prop where
  first : min x (u+v) ≤ H
  last : min y (u+v) ≤ H
  side : min u (x+y) ≤ H
  rest : min v (x+y) ≤ H
  one : min x u + min y v ≤ H
  two : min x v + min y u ≤ H

namespace TestPair
variable {H x y z u v w t : ℕ}

theorem flip (p : TestPair H x y u v) : TestPair H y x u v := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  constructor <;> omega

theorem other (p : TestPair H x y u v) : TestPair H x y v u := by
  obtain ⟨a,b,c,d,e,f⟩ := p
  constructor <;> omega

theorem lower (p : TestPair H x y u v) {a b : ℕ} (l : a ≤ x) (r : b ≤ y) :
    TestPair H a b u v := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  constructor <;> omega

theorem large (p : TestPair H x y u v) (size : H < t ∧ 4*H ≤ 3*t ∧ 2*t ≤ 3*H)
    (many : t ≤ u+v) (high : 2*H < x+t) : x+y ≤ H ∨ (2*y+t ≤ 2*H ∧ 2*(x+y)+t ≤ 4*H) := by
  obtain ⟨_,_,_,_,_,_⟩ := p
  omega

theorem cap {l : ℕ} (p : TestPair H x y u v) (q : TestPair H x z w l)
    (size : H < t ∧ 4*H ≤ 3*t ∧ 2*t ≤ 3*H) (many : t ≤ u+v)
    (more : t ≤ w+l) (high : 3*H < x+y+z+t) : x+t ≤ 2*H := by
  apply le_of_not_gt
  intro no
  have := p.large size many no
  have := q.large size more no
  omega

theorem triangle (p : TestPair H x y u (v+w)) (q : TestPair H y z v (w+u))
    (r : TestPair H z x w (u+v)) (size : H < t ∧ 4*H ≤ 3*t ∧ 2*t ≤ 3*H) (many : t ≤ u+v+w) :
    x+y+z+t ≤ 3*H := by
  apply le_of_not_gt
  intro high
  have ax := p.cap r.flip size (by omega) (by omega) high
  have ay := q.cap p.flip size (by omega) (by omega) (by omega)
  have az := r.cap q.flip size (by omega) (by omega) (by omega)
  have xy : H < x+y := by omega
  have yz : H < y+z := by omega
  have zx : H < z+x := by omega
  have uv : u+v ≤ H := by have := r.rest; omega
  have vw : v+w ≤ H := by have := p.rest; omega
  have wu : w+u ≤ H := by have := q.rest; omega
  have xu : x+u ≤ H := by have := p.two; omega
  have yv : y+v ≤ H := by have := q.two; omega
  have zw : z+w ≤ H := by have := r.two; omega
  omega

end TestPair
end SquareFold.Swing
