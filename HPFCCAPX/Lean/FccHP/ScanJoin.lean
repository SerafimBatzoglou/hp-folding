module

public import FccHP.RowScope

/-! Composition keeps every row set in the appropriate subword
unchanged, and the exposed tips give the missing through. -/
@[expose] public section
namespace FccHP.Seven
open Alphabet
variable {bits : ℕ} {pos : 0 < bits} {w : Word} {l m r s t o e a b c d i j : ℕ}
  {A B C : ℕ → Idx w} {x y : Idx w} {xs ys : List (Tag (period bits))}

namespace Scan
variable (p : Scan pos w l m o a) (q : Scan pos w m r a e)
include p q

theorem left (_lo : l ≤ s) (hi : s < m) : Row pos w o e s = Row pos w o a s := by
  funext x
  apply propext
  rw [Row,rows_join p.width.le q.width.le]
  refine or_iff_left ?_
  intro h
  have := q.scope s (hi.trans_le p.top) x h
  omega

theorem right (lo : m ≤ s) (hi : s < r) : Row pos w o e s = Row pos w a e s := by
  funext x
  apply propext
  rw [Row,rows_join p.width.le q.width.le]
  refine or_iff_right ?_
  intro h
  have := p.scope s (hi.trans_le q.top) x h
  omega

theorem append : Scan pos w l r o e := by
  have lm := p.nonempty
  have mr := q.nonempty
  have oa := p.width
  have ae := q.width
  refine ⟨by omega,q.top,by omega,?_,?_,?_,?_,?_,?_⟩
  · intro s bound x h
    rcases (rows_join oa.le ae.le).mp h with u|u
    · have := p.scope _ bound _ u; omega
    · have := q.scope _ bound _ u; omega
  · intro x lo hi mid
    by_cases lt : x.val < a
    · obtain ⟨s,u,v,h⟩ := p.cover x lo lt mid
      exact ⟨s,u,by omega,by rw [p.left q u v]; exact h⟩
    · obtain ⟨s,u,v,h⟩ := q.cover x (by omega) hi mid
      exact ⟨s,by omega,v,by rw [p.right q u v]; exact h⟩
  · intro s lo hi
    by_cases lt : s < m
    · unfold Shape; rw [p.left q lo lt]; exact p.shape _ lo lt
    · unfold Shape; rw [p.right q (by omega) hi]; exact q.shape _ (by omega) hi
  · intro s lo hi
    unfold Crosses
    rcases lt_trichotomy (s+1) m with lt|eq|gt
    · rw [p.left q lo (by omega),p.left q (by omega) lt]
      exact p.steps _ lo lt
    · obtain ⟨x,hx,endx⟩ := p.finish
      obtain ⟨y,hy,starty⟩ := q.start
      rw [show m-1 = s by omega] at hx endx
      rw [p.left q lo (by omega),p.right q eq.ge hi,eq]
      exact ⟨x,y,hx,hy,endx.join starty (.inl (by omega))⟩
    · rw [p.right q (by omega) (by omega : s < r),p.right q gt.le hi]
      exact q.steps _ (by omega) hi
  · rw [p.left q le_rfl lm]; exact p.start
  · rw [p.right q (by omega : m ≤ r-1) (by omega)]
    exact q.finish

end Scan
end FccHP.Seven
