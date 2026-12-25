module

public import SquareHP.ArchOrder

/-! Number the 22 exterior paths by the following arm, using
    index 21 for the final tail. -/
@[expose] public section
namespace SquareHP.Rails.Size.Program
open Draw
variable {s : Size} (B : s.Program) {t u : ℕ} {p : Site}

def connector (t : ℕ) :=
  if t = 0 then trail s.westX B.tail 0
  else if t = 21 then trail s.westX B.tail 1
  else if t = 11 then turnBack B.eastX B.R
  else arch s.westX B.eastX B.R (lowerRow (t-1))

theorem outer_span : s.westX < B.eastX := by
  have := s.guard_positive
  unfold westX eastX
  omega

theorem outer_large : (2:ℤ) ≤ B.R := by have := B.large; omega

theorem connector_cases (ht : t ≤ 21) (w : B.connector t p) :
    ((t = 0 ∨ t = 21) ∧ trail s.westX B.tail (↑(t/21:ℕ)) p) ∨
    (t = 11 ∧ turnBack B.eastX B.R p) ∨
    (0 < t ∧ t ≤ 20 ∧ t ≠ 11 ∧ (lowerRow (t-1):ℤ) ≤ 18 ∧
      arch s.westX B.eastX B.R (lowerRow (t-1)) p) := by
  unfold connector at w
  split_ifs at w
  · subst t; exact .inl ⟨.inl rfl,w⟩
  · subst t; exact .inl ⟨.inr rfl,w⟩
  · exact .inr (.inl ⟨by omega,w⟩)
  refine .inr (.inr ⟨by omega,by omega,by omega,?_,w⟩)
  unfold lowerRow
  split <;> omega

theorem connector_exclusive (ht : t ≤ 21) (hu : u ≤ 21) (h : B.connector t p)
    (k : B.connector u p) : t = u := by
  have a := B.outer_span
  have b := B.outer_large
  rcases B.connector_cases ht h with ⟨f,g⟩|⟨f,g⟩|⟨f,l,m,i,g⟩ <;>
    rcases B.connector_cases hu k with ⟨x,y⟩|⟨x,y⟩|⟨x,d,e,j,y⟩
  · have := g.1
    have := y.1
    omega
  · dsimp only [trail,turnBack,horiz,vert] at g y
    omega
  · exact (trail_apart a b (by omega) j (by omega) y g).elim
  · dsimp only [trail,turnBack,horiz,vert] at g y
    omega
  · omega
  · exact (turn_apart a b j y g).elim
  · exact (trail_apart a b (by omega) i (by omega) g y).elim
  · exact (turn_apart a b i g y).elim
  have same := arch_order a b i j g y
  unfold lowerRow at same
  split_ifs at same <;> omega

end SquareHP.Rails.Size.Program
