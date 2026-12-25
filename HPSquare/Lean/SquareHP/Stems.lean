module

public import SquareHP.RectPorts

/-! Replace the second edge of a straight lane by parallel stems and
    an exact rectangular traversal. Stems of zero extra height are
    included, as required for the numbered marks and the wall. -/
@[expose] public section
namespace SquareHP.Draw

def stem (s : ℕ) (p : Site) :=
  (p.1 = 1 ∨ p.1 = 2) ∧ -1 ≤ p.2 ∧ p.2 < s

def chamber (x : ℤ) (s w h : ℕ) (p : Site) := stem s p ∨ rect x s w h p

def inner (d s : ℕ) (x : ℤ) (w h : ℕ) (p : Site) :=
  (p.2 = -1 ∧ 0 ≤ p.1 ∧ p.1 ≤ d) ∨ chamber x s w h p

namespace Run
variable {d s w h : ℕ} {x : ℤ}

theorem stems (r : Run (1,s) (2,s) (w*h) (rect x s w h)) :
    Run (1,-1) (2,-1) (2*(s+1)+w*h) (chamber x s w h) := by
  have left := column 1 (-1) (show 0 < s+1 by omega)
  have right := (column 2 (-1) (show 0 < s+1 by omega)).reverse
  let U (p : Site) := rect 1 (-1) 1 (s+1) p ∨ rect x s w h p
  have front : Run (1,-1) (2,s) (s+1+w*h) U := by
    apply left.splice r
    · apply neighbor; dsimp; omega
    · unfold rect; intros; omega
    · exact fun _ h => .inl h
    exact fun _ h => .inr h
  rw [show 2*(s+1)+w*h = s+1+w*h+(s+1) by omega]
  apply front.splice right
  · apply neighbor; dsimp; omega
  all_goals simp only [U,rect,chamber,stem]; intros; omega

theorem detour (hd : 3 ≤ d) (r : Run (1,s) (2,s) (w*h) (rect x s w h)) :
    Run (0,-1) (d,-1) (d+2*s+w*h+1) (inner d s x w h) := by
  have left := row 0 (-1) (show 0 < 1 by decide)
  have right := row 3 (-1) (show 0 < d-2 by omega)
  rw [show 3+↑(d-2:ℕ)-1 = (d:ℤ) by omega] at right
  let U (p : Site) := rect 0 (-1) 1 1 p ∨ chamber x s w h p
  have front : Run (0,-1) (2,-1) (1+(2*(s+1)+w*h)) U := by
    apply left.splice (stems r)
    · apply neighbor; dsimp; omega
    · unfold chamber stem rect; intros; omega
    · exact fun _ h => .inl h
    exact fun _ h => .inr h
  rw [show d+2*s+w*h+1 = 1+(2*(s+1)+w*h)+(d-2) by omega]
  apply front.splice right
  · apply neighbor; dsimp; omega
  all_goals simp only [U,inner,chamber,stem,rect]; intros; omega

end Run
end SquareHP.Draw
