module

public import FccHP.TranslatedPair

/-! If two P sites are available across a gate, both are in the same
physical marker row. Only three steps of the opposite crest are used. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y z d v p q : Site}
  {r s t a b c : ℤ} {n m : ℕ} {g h : ℤ → ℤ}

theorem Contact.no_earlier (u : Contact x y d v p r s t) (e : Contact x z d v p a b c)
    (upper : f.Crest y (-d) (-v) (-p) (-q) n g) (room : 3 ≤ n)
    (other : f.Sole (-d) (z+ -d)) : r ≤ a := by
  by_contra! lt
  have := u.row
  have := u.height
  have := e.row
  have := e.height
  have := u.col
  have := e.col
  have low : 1 ≤ r-a := by omega
  have high : r-a ≤ 2 := by omega
  have col : Small n (s-b) := by unfold Small; omega
  have site : z = grid y (-d) (-v) (-p) (r-a) (s-b) (t-c) := by
    rw [e.place,u.place]
    simp only [grid,sub_zsmul,zsmul_neg]
    abel
  have ht := upper.ahead (r-a) low (by omega)
  rcases (show t-c = -1 ∨ t-c = 0 by omega) with eq|eq
  · rw [site,eq,← ht] at other
    have drop := upper.drop_of_sole (by unfold Small; omega) col other
    have := upper.ahead (r-a+1) (by omega) (by omega)
    omega
  · have white := (upper.side (r-a) (s-b) (by unfold Small; omega) col).1.2
    have black := other.base
    rw [add_sub_cancel_right,site,show t-c = g (r-a)+1 by omega,grid_normal] at black
    exact white black

theorem Contact.unique_row (u : Contact x y d v p r s t) (e : Contact x z d v p a b c)
    (left : f.Crest y (-d) (-v) (-p) (-q) n g) (room : 3 ≤ n)
    (right : f.Crest z (-d) (-v) (-p) (-q) m h) (wide : 3 ≤ m)
    (sy : f.Sole (-d) (y+ -d)) (sz : f.Sole (-d) (z+ -d)) :
    r = a ∧ t = c ∧ z = y+(b-s) • v ∧ -1 ≤ b-s ∧ b-s ≤ 1 := by
  have eq := le_antisymm (u.no_earlier e left room sz) (e.no_earlier u right wide sy)
  have := u.height
  have := e.height
  have := u.parity
  have := e.parity
  have et : t = c := by omega
  refine ⟨eq,et,?_,by omega,by omega⟩
  rw [e.place,u.place,eq,et,grid,grid,sub_zsmul]
  abel

end FccHP.Fold
