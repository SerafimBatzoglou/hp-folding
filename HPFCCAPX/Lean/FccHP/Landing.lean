module

public import FccHP.Spacing

/-! A crossing at the next peak must use the same opposite patch,
and its endpoint forces a drop there. -/
@[expose] public section
namespace FccHP.Fold
variable {w : Word} {f : Fold w} {x y d v p q u : Site}
  {h g : ℤ → ℤ} {n m : ℕ} {r j i z k t b e l a : ℤ}

theorem FlatSpan.landing (s : FlatSpan h t)
    (c : Contact (grid x d v p t b (h t)) u d v p e l a) :
    u = grid x d v p (t+e) (b+l) (h (t+e)+3) := by
  have row := c.row
  have len := s.long
  have ht := s.rows t (by omega) le_rfl
  have height := c.height
  have eq : h (t+e)+3 = h t+a := by
    by_cases u' : e = 1
    · rw [u',s.last]; omega
    · have := s.rows (t+e) (by omega) (by omega)
      omega
  rw [c.place,eq,grid,grid,grid,add_zsmul,add_zsmul,add_zsmul]
  abel

namespace Facing
variable (A : f.Facing x y d v p q n m h g r j i)
include A

theorem receive (span : FlatSpan h t) (room : t+2 ≤ n) (wide : t+3 ≤ m)
    (col : Small n (b+l)) (col' : Small m (j-(b+l)))
    (c : Contact (grid x d v p t b (h t)) u d v p e l a)
    (sole : f.Sole (-d) (u+ -d)) :
    u = grid y (-d) (-v) (-p) (r-(t+e)) (j-(b+l)) (g (r-(t+e))) ∧
      g (r-(t+e)+1) = g (r-(t+e))-1 ∧ gap g h r i (t+e) = 3 := by
  have lt := span.long
  have er := c.row
  have rr := A.meet.row
  obtain ⟨⟨sep,_⟩,white⟩ := A.adjacent span room (by omega)
    (z := t+e) (by omega) (by omega) col col'
  have site := span.landing c
  have black := sole.base
  rw [add_sub_cancel_right,site] at black
  have exactGap : gap g h r i (t+e) = 3 := by
    unfold gap at sep ⊢
    by_contra ne
    exact white _ (by omega) (by omega) black
  have target : u = grid y (-d) (-v) (-p) (r-(t+e)) (j-(b+l)) (g (r-(t+e))) := by
    unfold gap at exactGap
    rw [A.shift,site,show i-g (r-(t+e)) = h (t+e)+3 by omega]
  rw [target] at sole
  exact ⟨target,A.upper.drop_of_sole (by unfold Small; omega) col' sole,exactGap⟩

end Facing
end FccHP.Fold
